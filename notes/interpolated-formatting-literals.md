# Interpolated Formatting Literals

## Motivation

WX currently provides a functional API for constructing formatted text through `string::Builder`, `WriteStr`, and `Format`.

A typical use looks like this:

```wx
string::Builder::new(buffer)
    .write_str("Address: ")
    .write(address.format_hex())
    .write_char(' ')
    .write(value)
    .len()
```

This API is composable and allocation-conscious, but writing longer strings requires repetitive calls for literal text and individual values.

Introduce interpolated formatting literals as syntax sugar over the existing formatting API. The goal is to make text construction more convenient without introducing a separate formatting system, runtime machinery, or formatting mini-language.

## Syntax

Use the `$` prefix to distinguish interpolated formatting literals from ordinary string literals:

```wx
$"Hello, {name}!"
$"Address: {address.format_hex()}"
$"Score: {score}"
```

Ordinary string literals remain unchanged:

```wx
"Hello, {name}!" // Ordinary string containing literal braces.
$"Hello, {name}!" // Interpolated formatting literal.
```

Expressions inside `{}` are ordinary WX expressions. They can contain function calls, constructors, nested expressions, and arbitrary formatter compositions.

There are no special formatting specifiers. Formatting behavior is expressed through ordinary WX values and functions.

## Formatting model

An interpolated formatting literal produces a value implementing `Format`, rather than immediately producing a `String`.

Conceptually, it represents a sequence of literal text segments and formatting expressions.

For example:

```wx
$"Address: {address.format_hex()}, score: {score}"
```

Is conceptually equivalent to:

```wx
w
    .write_str("Address: ")
    .write(address.format_hex())
    .write_str(", score: ")
    .write(score)
```

The compiler should lower the literal directly into the corresponding formatting operations. It does not need to generate a runtime format string, parse formatting instructions, or allocate an intermediate string.

The exact lowering representation is an implementation detail.

## Composition with existing APIs

Formatting literals integrate with the existing `Format` and `WriteStr` traits.

They can be passed to any function accepting `Format`, including `WriteStr::write`:

```wx
let len = string::Builder::new(buffer)
    .write($"Address: {address.format_hex()}, score: {score}")
    .len();
```

Multiple formatting literals can be chained:

```wx
builder
    .write($"Player: {player.name}")
    .write($", score: {player.score}")
    .write_char('\n')
```

The same formatting literal can be written to different sinks, including string builders, byte sinks, network writers, and custom output implementations.

Formatting literals do not choose an output destination or allocation strategy.

## Composable formatters

Formatting behavior should be represented by ordinary types implementing `Format`.

Existing formatter adapters, such as `fmt::Hex`, can be used directly inside interpolation expressions:

```wx
$"Address: {address.format_hex()}"
```

Additional formatting operations, such as padding, alignment, truncation, and escaping, should follow the same model.

For example, padding can be expressed as a composable adapter:

```wx
$"Address: {address.format_hex().pad_left(8, '0')}"
```

Formatter adapters should generally accept any value implementing `Format`, allowing them to compose independently of the underlying value type.

No dedicated syntax should be introduced for individual formatting options.

## Semantics

The following properties are intended:

- Expressions inside interpolation braces are ordinary WX expressions.
- Expressions are evaluated exactly once, from left to right.
- Literal text is written directly to the destination sink.
- Interpolated values are written through their `Format` implementation.
- No intermediate string allocation is required.
- Formatting literals can be used with any compatible `WriteStr` implementation.
- Formatting literals are values and can be passed to functions, stored where their inferred types permit, and composed with other formatting values.

## Escaping

Literal braces must be representable inside interpolated literals.

Proposed escaping:

| Syntax | Meaning |
|---|---|
| `{expr}` | Interpolate an expression |
| `{{` | Literal `{` |
| `}}` | Literal `}` |

Example:

```wx
$"Object: {{ name: {name} }}"
```

Result:

```text
Object: { name: example }
```

## Design constraints

The implementation should preserve the existing formatting architecture:

- No separate formatting trait hierarchy.
- No runtime format-string parser.
- No implicit string allocation.
- No formatting-specific mini-language.
- No special formatting behavior tied to individual primitive types.
- No requirement for the compiler to understand individual formatter adapters.

The compiler only needs to recognize interpolation boundaries, parse the enclosed expressions, and lower the literal into existing formatting operations.

## Open implementation questions

These decisions can be finalized during implementation:

1. **Compiler lowering:** Whether to represent interpolation as a dedicated HIR expression or lower it directly into existing call expressions.
2. **Temporary values:** How to represent the generated formatting value and ensure correct evaluation order and lifetime behavior.
3. **Nested syntax:** How interpolation interacts with nested string literals, blocks, and expressions containing braces.
4. **Multiline literals:** Whether interpolated literals support the same multiline syntax and indentation rules as ordinary strings.
5. **Raw interpolation:** Whether a raw interpolated variant is necessary and how it should interact with existing raw string syntax.
6. **Formatter composition:** Whether adapters such as padding should use constructors, extension methods, or both.

## Summary

Interpolated formatting literals (`$"..."`) provide concise syntax for composing text and formatted values.

They are compile-time syntax sugar over `WriteStr` and `Format`, not a separate string-formatting facility.

The underlying model remains simple:

- `String` represents text data.
- `Format` describes how a value writes itself.
- `WriteStr` describes where text is written.
- `$"..."` composes literal text and formatting expressions into a `Format` value.
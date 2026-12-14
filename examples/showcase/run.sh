#!/usr/bin/env bash
# Checks and builds every showcase package, then enables each commented
# `// ── TOGGLE: name` block of its main.wx, one at a time, and shows the
# compiler error it produces. The sources themselves always stay valid.
#
# In an editor, select the lines of a block and uncomment them (Cmd+/ or
# Ctrl+/) to see the same error. Lines that were prose comments are written
# `// // text`, so they stay comments after one level is removed.
#
#   examples/showcase/run.sh              # everything
#   examples/showcase/run.sh 01_memories  # one package
set -u
cd "$(dirname "$0")/../.."

WX=${WX:-./target/debug/wx}
OUT=$(mktemp -d)
status=0

for dir in examples/showcase/${1:-*}/; do
    name=$(basename "$dir")
    [ -f "$dir/wx.json" ] || continue
    echo "━━ $name"
    if ! $WX build "$dir" -o "$OUT/$name.wasm" >"$OUT/log" 2>&1; then
        cat "$OUT/log"; status=1; continue
    fi
    echo "   builds ($(wc -c <"$OUT/$name.wasm" | tr -d ' ') bytes)"

    count=$(grep -c '^// ── TOGGLE' "$dir/main.wx")
    for ((k = 1; k <= count; k++)); do
        # A sibling directory, so relative `dependencies` paths still resolve.
        tmp="examples/showcase/.work-$name"
        rm -rf "$tmp"; mkdir -p "$tmp"
        cp "$dir"/*.wx "$dir/wx.json" "$tmp/"
        title=$(python3 - "$tmp/main.wx" "$k" <<'PY'
import sys
path, which = sys.argv[1], int(sys.argv[2])
out, n, active, title = [], 0, False, ""
for line in open(path).read().split("\n"):
    if line.startswith("// ── TOGGLE"):
        n += 1
        active = n == which
        if active:
            title = line.split(":", 1)[1].split("(")[0].strip()
    elif active and line.startswith("//"):
        line = line[3:] if line.startswith("// ") else line[2:]
    out.append(line)
open(path, "w").write("\n".join(out))
print(title)
PY
)
        echo "   ✗ $title (expected to be rejected):"
        if $WX check "$tmp" >"$OUT/log" 2>&1; then
            echo "     UNEXPECTEDLY ACCEPTED"; status=1
        else
            sed -E "s#[^ ]*\.work-([0-9a-z_]+)/#\1/#; s/^/     /" "$OUT/log"
        fi
        rm -rf "$tmp"
    done
done
rm -rf "$OUT"
exit $status

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
pin=698e379525f44cf422bc1dbd43efe8495a76ab87
dir="$PWD/.lake/conformance"
src="$dir/upstream"
plugin="$PWD/.lake/build/bin/bpflean-conformance"
lake build bpflean-conformance
mkdir -p "$dir"
if [[ ! -d "$src/.git" ]]; then
  git clone --no-checkout https://github.com/Alan-Jowett/bpf_conformance.git "$src"
fi
if ! git -C "$src" cat-file -e "$pin^{commit}" 2>/dev/null; then
  git -C "$src" fetch origin "$pin"
fi
git -C "$src" checkout --detach "$pin"
git -C "$src" submodule update --init --recursive
[[ "$(git -C "$src" rev-parse HEAD)" == "$pin" ]]
[[ -z "$(git -C "$src" status --porcelain)" ]]
cmake -S "$src" -B "$dir/build"
cmake --build "$dir/build" --target bpf_conformance_runner -j 4
runner=("$dir/build/bin/bpf_conformance_runner" --plugin_path "$plugin" --cpu_version v4)
# Establish the default group selection directly from the unmodified directory.
"${runner[@]}" --test_file_directory "$src/tests" >"$dir/directory.log" || {
  cat "$dir/directory.log"
  exit 1
}
grep -E '^(SKIP:|Passed )' "$dir/directory.log"
[[ $(grep -c '^SKIP:' "$dir/directory.log") == 1 ]]
grep -q '^SKIP: ".*/callx.data" Test file contains unsupported instructions.' "$dir/directory.log"
grep -qx 'Passed 312 out of 312 tests\.' "$dir/directory.log"
# Pass precisely those 312 files to the same runner. No result filters.
selection=$(mktemp -d "$dir/v4.XXXXXXXX")
trap 'rm -f "$selection"/*.data; rmdir "$selection"' EXIT
for file in "$src"/tests/*.data; do
  [[ ${file##*/} == callx.data ]] || ln -s "$file" "$selection/"
done
"${runner[@]}" --test_file_directory "$selection" | tee "$dir/v4.log"
grep -qx 'Passed 312 out of 312 tests\.' "$dir/v4.log"
[[ $(grep -c '^PASS:' "$dir/v4.log") == 312 ]]
if grep -Eq '^(FAIL|ERROR|SKIP|UNKNOWN):' "$dir/v4.log"; then exit 1; fi
echo "RFC v4 at $pin: 312/312 passed, 0 failures, 0 skips"

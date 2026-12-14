#!/usr/bin/env bash
# Apply the Lean 4.37 API change only to this checkout's pinned dependency.
set -euo pipefail
cd "$(dirname "$0")"
dep=.lake/packages/GaussianField
rev=e28a381288f0c6cdd275f9fd84cfb1b20feea957
lake env true
if [[ "$(git -C "$dep" rev-parse --show-toplevel)" != "$(pwd -P)/$dep" ||
      "$(git -C "$dep" rev-parse HEAD)" != "$rev" ]]; then
  echo "Expected a local GaussianField checkout at $dep, revision $rev" >&2
  exit 1
fi
patch="$(pwd -P)/GaussianField.patch"
if ! git -C "$dep" apply --reverse --check --quiet "$patch"; then
  git -C "$dep" apply "$patch"
fi

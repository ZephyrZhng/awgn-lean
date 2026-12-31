#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

# Every library file must be reachable from the module imported by Audit.lean.
diff -u <(find AWGN -type f -name '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g' -e 's/^/import /' | sort) \
        <(grep '^import AWGN\.' AWGN.lean | sort)

lake --wfail build AWGN
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose AWGN

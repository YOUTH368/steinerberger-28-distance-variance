#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake env lean --version
for src in ConeCalibrationSharpAllNarrow.lean ConeCalibrationRemainderNarrow.lean ConeCalibrationProfileRigidity.lean; do
  lake env lean -DwarningAsError=true "$src"
done

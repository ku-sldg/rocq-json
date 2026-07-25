# Project TODO

## Recover and benchmark the historical Elpi-string bridge

The presentation currently explains the direct structural conversion from an
Elpi `string` to a Rocq `string` term qualitatively. Do not attach a speedup to
this design until the historical comparison is reproducible.

- Locate the exact naive historical implementation and record its provenance:
  commit or snapshot, date, and source location. Do not silently substitute a
  reconstructed baseline; label a synthetic reconstruction explicitly if one
  is eventually useful.
- Isolate the historical and current implementations under the same Rocq/Elpi
  versions, build configuration, and hardware.
- Measure derivation time, rather than extracted decoder runtime, over controlled
  constructor counts (at least 16, 32, 64, 128, and 256) and constructor/tag
  lengths.
- Use warmups and repeated samples, report a distribution or median, and record
  a timeout as a timeout rather than extrapolating a completion time.
- Before comparing timings, require both versions to pass the same representative
  regression and stress cases and to produce generated proofs that Rocq accepts.
- Add quantitative results to the talk only after the experiment is reproducible,
  with the historical or synthetic status of the baseline stated accurately.

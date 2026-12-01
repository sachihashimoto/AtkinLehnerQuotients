# Certificates

Saved transcripts of the runs that prove the paper's CM identifications and
triple covers. "Proved" lines come from exact-arithmetic certificates
(`src/cm_certify.m`, `CertifyTripleCoverMap` in `src/triple_covers.m`);
"confirmed" lines are numerical only. See "Confirmed vs. proved" in
`CLAUDE.md`.

All three were run with Magma V2.30-1 on 2026-12-01, from the repository root.

| File | Command | Commit | What it proves |
| --- | --- | --- | --- |
| `plane_table.log` | `magma -b scripts/make_plane_multiplicity_table.m` | 3040fdc | At each of the 14 genus 3 and 4 levels with an exceptional point (178, 183, 246, 290, 310, 318, 329, 430, 455, 510, 137, 311, 370, 399): every CM label and the cusp label, that the exceptional point is neither cusp nor CM, and that it lies on a plane through a proved CM pair. |
| `exceptional_table.log` | `magma -b scripts/make_exceptional_table.m` | 3040fdc | For the 11 covers in the triple-cover fiber table: the CM labels on each top curve, and that the CM partners in each exceptional point's fiber are CM of the stated discriminants ("CM partners proved for discs ... of ..."). |
| `triple_cover_maps.log` | `magma -b scripts/certify_triple_cover_maps.m` | the commit that adds this file | Every cached map `data/starmodels/map_<M>_<label>.m` (49 maps, including the 11 above) lands on its curve, has degree 3, and has pullback differential `c*h`, through the Sturm bound. Two maps with the same pullback differential differ by a translation of E, so this fixes the fibers used in `exceptional_table.log`. |

`exceptional_table.log` loads the maps from the cache and does not rebuild
them, which is why it takes about a minute; `triple_cover_maps.log` is the
check that those cached maps are the right ones. The commit that adds
`CertifyTripleCoverMap` changes no code the other two runs use.

What none of these covers: the genus 5 to 8 point searches record point counts
per level, not proved CM labels.

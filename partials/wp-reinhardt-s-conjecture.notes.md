# Relay notes for wp-reinhardt-s-conjecture (prize: )


## Leg 2: fable  (08:30, 7 min, ended: exit)
File stats: proved lemmas 5, sorries 1, lines 133 (was 0 / 1 / 9)
# notes_fable: wp-reinhardt-s-conjecture (leg 2, fable, 29 Nov 2026)

## Verdict
STALLED. Target is the faithful Reinhardt conjecture (lattice form): every centrally
symmetric convex body K in the plane has lattice packing density >= (8-4sqrt2-log 2)/(2sqrt2-1)
= 0.902414. Statement audited: no loophole (the sSup set is bounded by 1, now Lean-proved, and
Packs/covol/volume are the standard notions). Open since 1934; only a claimed proof (Hales and
Vajjha, Packings of Smoothed Polygons, arXiv 2405.04331, about 260 pages, optimal control,
computer assisted, no Lean). Best proved lower bound is Tammela 1970, 0.8926 < 0.9024.

## State of proofs/wp-reinhardt-s-conjecture.lean (compiles, ONE sorry, 08:29)
Namespace OMA.ReinhardtAux. Backup: .oma/scratch/reinhardt_onesorry_ok_0829.lean
- core (SORRY, the open conjecture in Minkowski form): for K compact convex symmetric with
  nonempty interior there are b1 b2 with covol != 0, no nonzero lattice v with (1/2) v in
  interior K, and smoothedOctagonDensity <= vol K / covol b1 b2.
- packs_of_half_notMem (proved): symmetric convex K, halves of nonzero lattice points outside
  interior K  ==>  Packs K b1 b2.
- det_eq (proved): basisFun.toBasis.det ![b1,b2] = b1 0 * b2 1 - b1 1 * b2 0.
- density_le_one (proved, axiom-clean): Packs K b1 b2, covol != 0, K compact convex
  ==>  vol K / covol <= 1. Blichfeldt (exists_pair_mem_lattice_not_disjoint_vadd) on
  ZSpan.fundamentalDomain of Basis.mk, ZSpan.measure_fundamentalDomain, Convex.addHaar_frontier.
- bddAbove_density (proved): the density set is BddAbove (by 1).
- OMA.solution: glue = core + packs_of_half_notMem + le_csSup bddAbove_density.

## Exact remaining gap
core only, i.e. existence of an admissible lattice for 2K with det <= vol K / 0.902414 for
EVERY symmetric convex body. This is the full open conjecture; no part of the difficulty moved.

## Dead ends / do not repeat
- No misformalization exploit: an unbounded density set would give sSup = 0 and make the target
  FALSE, and density_le_one shows it is bounded anyway.
- Known theorems are too weak: Mahler/Fejes Toth hexagon gives sqrt12/4 = 0.866, Ennola 0.8925,
  Tammela 0.8926. None reaches 0.9024, so no literature port closes core.
- Do not run oma_check.sh on the sorry file (it rejects on the sorry). Direct compile (7 s):
  FC=/workspace/left-to-solve/repo/.oma/formal-conjectures
  lake +$(cat $FC/lean-toolchain) -d $FC env lean $PWD/proofs/wp-reinhardt-s-conjecture.lean
- Lean gotchas met: Countable instance needs  change Countable (Submodule.span Z (Set.range b))
  (no Set ascription); interior_neg does not exist, use interior_maximal + isOpen_interior.neg.

## Leg 2: fable  (17:07, 118 min, ended: no_progress)
File stats: proved lemmas 115, sorries 1, lines 3508 (was 5 / 1 / 133)
# notes_fable: wp-reinhardt-s-conjecture (relay leg 2b, fable, 2 Dec 2026, 15:09 - 17:06)

## Verdict
STALLED on the open conjecture. Target = faithful Reinhardt conjecture (open; only the
Hales-Vajjha arXiv 2405.04331 claim, about 260 pages, no Lean). No loophole (re-audited 2 Dec).
This leg reduced the single sorry to the classical extremal form on normalized polygons,
proved that this reduction is lossless (Reinhardt-Mahler structure theorem, Reinhardt's density
formula, core_min_of_target) and proved the classical unconditional bounds, all axiom-clean.

## State of proofs/wp-reinhardt-s-conjecture.lean (compiles, ONE sorry = core_min, 17:06)
3508 lines (191 KB, cap 512 KiB), 116 theorems + 4 defs, namespace OMA.ReinhardtAux.
tools/lint.py flags only the sorry. Axioms of all unconditional theorems checked clean.
Latest good backup: .oma/scratch/reinhardt_hexform_ok_40_last.lean (certificate-form variant
of the open core: reinhardt_hexform_ok_18_final.lean; start of this leg:
reinhardt_leg2b_start_1509.lean). Dev copy: .oma/scratch/reinhardt_dev.lean
Direct compile (about 25 s):
  FC=/workspace/left-to-solve/repo/.oma/formal-conjectures
  lake +$(cat $FC/lean-toolchain) -d $FC env lean $PWD/proofs/wp-reinhardt-s-conjecture.lean

### The one open lemma (classical extremal form of Reinhardt's problem, polygons)
core_min: for every finite symmetric F in the plane with interior (convexHull F) nonempty, if
the REGULAR hexagon is inscribed ((1,0), (1/2, sqrt3/2) and their difference lie in
frontier (convexHull F)) and is a SMALLEST inscribed affinely regular hexagon
  (hmin: for all p1 p2 with p1, p2, p2 - p1 in frontier (convexHull F): sqrt3/2 <= covol p1 p2),
and no inscribed affinely regular hexagon is large
  (hmax: for all such p1 p2: 3 * covol p1 p2 < c * vol (convexHull F), c = smoothedOctagonDensity;
   otherwise density_ge_three_covol_div_vol already gives density >= c),
then   2 * sqrt 3 * c <= vol (convexHull F)     (about 3.126).
So only polygons whose inscribed hexagons all have determinant in [sqrt3/2, c vol / 3) and
whose area would lie in (2.879, 3.126) are left.
Equivalent to the conjecture: core_min implies the target (proved chain), and the converse
follows from the now PROVED Reinhardt-Mahler structure theorem (density_eq_of_min_hexagon). Sanity: the regular hexagon
itself violates the minimality hypothesis (hexagon through edge midpoints is smaller); the disc
satisfies it and has area pi > 3.126.

### Proved chain target <= core_min
OMA.solution = main_of_poly
  main_of_poly: density_of_sandwich (density_mono, volume_smul_body) + poly_approx
    (exists_mem_interior_convexHull_affineBasis + compactness): K <= polygon <= (1+eps) K.
  density_of_poly: exists_min_hexagon (compactness of the set of inscribed hexagons) +
    exists_normalizing_map + density_image_eq (linear invariance: covol_map, packs_image,
    density_image_ge); minimality transfers through covol_map.
  density_of_norm_poly: if some inscribed hexagon has c vol <= 3 covol, done by
    density_ge_three_covol_div_vol; else core_min gives the area bound, then density_ge_of_hexagon for the
    regular hexagon (hexagon_admissible, gauge_lattice_ge_one, packs_of_half_notMem,
    bddAbove_density / density_le_one = Blichfeldt), covol_regular.

### Unconditional theorems (axioms checked: propext, Classical.choice, Quot.sound)
three_quarters_le_density            3/4 <= latticePackingDensity K
sqrt_three_div_two_le_density        sqrt 3 / 2 <= latticePackingDensity K   (Mahler, Fejes Toth)
latticePackingDensity_le_one         density <= 1
density_ge_of_hexagon                vol K / (4 covol p1 p2) <= density (any inscribed hexagon)
density_ge_three_covol_div_vol       3 covol p1 p2 / vol K <= density (any inscribed hexagon)
density_ge_of_strip                  vol K / ((4AC-(A+C-B)^2) covol e1 e2) <= density (circumscribed)
density_ge_of_two_point              vol K / (4 covol p q) <= density when gauge p = gauge q = 1 and
                                     p + q, q - p are not interior (gauge_lattice_ge_one_of_two,
                                     gauge_two_cone: classical two-point admissibility criterion)
area_bounds_of_regular_hexagon       regular hexagon inscribed => 3 sqrt3/2 <= vol K <= 2 sqrt3
packs_iff_half_notMem                Minkowski: Packs K b1 b2 <-> no nonzero lattice point has its
                                     half in interior K (half_notMem_of_packs is the new direction)
covol_bounds_of_hexagon              vol K / 4 <= covol p1 p2 and 3 covol p1 p2 <= vol K
covol_ratio_of_hexagons              3 covol (p) <= 4 covol (q) for any two inscribed hexagons
area_ge_three_of_min_regular         Mahler in extremal form: all inscribed hexagons covol >= sqrt3/2
                                     => vol K >= 3 (core_min needs 3.126)
reinhardt_iff_area_of_min_regular    for K with the regular hexagon smallest inscribed:
                                     target inequality <-> 2 sqrt3 c <= vol K (core_min is
                                     EQUIVALENT to the target on its class)
reinhardt_iff_core                   SORRY-FREE EQUIVALENCE (16:59, axioms clean): the target for all K
                                     <-> CoreMinStatement (def = statement of core_min).
                                     main_of_core (H : CoreMinStatement) is the sorry-free reduction
                                     (density_of_norm_poly', density_of_poly' are the H-parametrized
                                     copies); ready to be filed as a reduction with H1 := CoreMinStatement
density_pos, le_density_of_packs, reinhardt_of_packs, smoothedOctagonDensity_pos   interface lemmas
area_window_of_min_regular           class of core_min: 3 <= vol K <= 2 sqrt3 proved (needed 3.126)
area_ge_of_min_hexagon               smallest inscribed hexagon of determinant d => vol K >= 2 sqrt3 d
                                     (conjecture: 4 c d); axioms clean
minkowski_of_admissible              Minkowski, gauge form: admissible lattice => vol K <= 4 covol
hmax_of_hmin                         the last hypothesis of core_min follows from hmin and
                                     area < 2 sqrt3 c (so it is redundant, kept only as a free gift)
core_min_of_target                   LOSSLESS: the target (for all K) implies the statement of
                                     core_min (even without hmax), sorry-free; with main_of_poly the
                                     open lemma is equivalent to the conjecture
exists_optimal_lattice               a densest lattice packing exists (the sSup is attained)
exists_density_formula               every K has frontier points p1, p2, p2 - p1 with
                                     density = vol K / (4 covol p1 p2)
reinhardt_iff_min_hexagon            target <-> 4 c covol(smallest hexagon) <= vol K
density_eq_of_min_hexagon            REINHARDT'S FORMULA (16:51): density = vol K / (4 covol p1 p2) for
                                     a smallest inscribed affinely regular hexagon
reinhardt_iff_hexagon                target inequality for K <-> some inscribed hexagon has
                                     c <= vol K / (4 covol)   (the hexagon form loses nothing)
hexagon_of_packs                     packing lattice => inscribed hexagon, 4 covol <= covolume
density_le_of_hexagon_lower          all inscribed hexagons covol >= d => density <= vol/(4d)
hexagon_of_admissible                STRUCTURE THEOREM, hard half (16:49): u1 u2 with covol != 0 and
                                     gauge (m u1 + n u2) >= 1 for all integer (m,n) != 0 => an
                                     inscribed affinely regular hexagon with covol <= covol u1 u2
                                     (first minimum of the gauge on the lattice via a finite box,
                                     gcd = 1, Bezout row vector, two_point_of_row / hexagon_of_row,
                                     hexagon_of_two_point; cr_combo, coA_smul', coB_smul')
hexagon_of_two_point                 sliding lemma (16:40): gauge p = gauge q = 1,
                                     p + q and q - p not interior => an inscribed affinely regular
                                     hexagon with covol <= covol p q (IVT on
                                     s -> g((q - s p) + g(q - s p) p) - g(q - s p); direction chosen
                                     by convexity; hexagon_of_two_point_aux)
exists_min_hexagon                   a smallest inscribed affinely regular hexagon exists
density_image_eq                     linear invariance of the density
reinhardt_closedBall, reinhardt_ellipse     target inequality for discs and ellipses
one_le_density_of_hexagon_body, reinhardt_of_hexagon_body   hexagons / parallelograms tile
smoothedOctagonDensity_bounds        0.9 < c < 0.905;  sqrt_three_div_two_lt_smoothedOctagonDensity
Supporting: zero_mem_interior, gauge_cone_ge, gauge_pos_of_ne, eq_zero_of_combo,
covol_ne_zero_of_hexagon, covol_two_smul, gauge_combo_le, parallelepiped_subset,
volume_parallelepiped_eq, parallelepiped_inter_subset, volume_span_singleton,
three_covol_le_volume, defs cr / coA / coB (co_expand, coA_combo, coB_combo, continuity),
star_le, star_le', covol_strip, tip_pair, co_rot2, co_rot3, excl, hexpart_coords,
volume_three_parallelepipeds, volume_abs_region, area_bound (vol K >= (M1+M2+M3) covol),
strip_area_pos, volume_coA_level / coB / coAB, mem_shifted_pp, strip_hexagon_volume_le,
norm_eq_one_of, packs_mono, density_nonneg.

## How the sqrt3/2 proof goes (two lattices, per inscribed hexagon with covolume d, V = vol K)
Lattice A (2 p1, 2 p2): density >= V/(4d). Lattice B (tiling lattice of the circumscribed
hexagon |a| <= M3, |c| <= M2, |a+c| <= M1, M_i = max edge heights): density >= V/(Q d) with
Q = 4 M3 M2 - (M3+M2-M1)^2 <= sigma^2/3, sigma = M1+M2+M3, and V >= sigma d (area_bound), so
density >= 3d/V. max(V/(4d), 3d/V) >= sqrt3/2. Worst case = regular 12-gon with an unluckily
rotated hexagon; beating sqrt3/2 needs the choice of the hexagon (critical lattice), i.e.
Ennola 0.8925 / Tammela 0.8926 / the full Hales-Vajjha optimal control. Not attempted.

## Exact remaining gap
core_min (above). Numerically: proved sqrt3/2 = 0.8660 for all bodies, target 0.902414; in
extremal form (regular hexagon smallest inscribed): area >= 3 is PROVED
(area_ge_three_of_min_regular), area <= 2 sqrt3 = 3.464 is proved, the conjecture needs
area >= 2 sqrt3 c = 3.126. The hypothesis hmax of core_min is now redundant (it follows from
hmin and the negation of the conclusion through density_eq_of_min_hexagon) but harmless.
Next rung in the literature: Ennola 0.8925 / Tammela 0.8926, i.e. area >= 3.092 in extremal form.

## Ideas for a next leg (none closes core_min; each is a real sub-lemma)
- DONE this leg (16:40 - 16:51): the converse structure theorem, see hexagon_of_admissible,
  hexagon_of_packs, density_eq_of_min_hexagon, reinhardt_iff_hexagon. Old plan kept for reference:
  (1) packing lattice -> two-point lattice (scale until a
  lattice point hits the boundary, then compress the rows; needs discreteness of the lattice);
  (2) two-point lattice (p, q) -> inscribed hexagon of no larger determinant: DONE
  (hexagon_of_two_point). (1a) row lemma DONE 16:46 (two_point_of_row, hexagon_of_row): p on
  the boundary, w with g(w + k p) >= 1 for all integers k => inscribed hexagon with
  covol <= covol p w. Remaining: (1b) a reduced
  basis: first minimum p of the gauge over the lattice (needs finiteness of sublevel sets,
  |m| D <= g(x) max_K |cr(., u2)|), primitive, Bezout for a row vector at height D.
- Mahler's first-order condition for a smallest inscribed hexagon (supporting lines at the six
  vertices forming a hexagon whose sides are bisected by them; that hexagon has area 4 covol).
- Turning the file into a reduction: DONE in substance, main_of_core (H : CoreMinStatement) is
  sorry-free and reinhardt_iff_core shows H1 is equivalent to the target (so the reduction is
  lossless but also not easier than the conjecture).

## Dead ends / do not repeat
- Known proved bounds stop at 0.8926 < 0.9024; no literature port closes the core.
- Certificate form of the open core (inscribed or circumscribed hexagon certificate, area
  window 2.879 < vol < 3.126) is kept in backup reinhardt_hexform_ok_18_final.lean; the lemmas
  density_ge_of_strip, strip_admissible, density_ge_three_covol_div_vol remain in the file.
- The converse reduction (packing lattice gives an inscribed hexagon with 4 covol <= covolume,
  the Reinhardt-Mahler structure theorem) was not attempted: needs a lattice deformation argument.
- oma_check.sh on the sorry file: ran once at 16:01, exit 75 (PC checker unavailable), no
  verdict. Use the direct compile and python3 -I tools/lint.py FILE data/catalog.json.
- Lean gotchas: push_neg deprecated (use rw [not_or, not_not]); Set.mem_setOf_eq deprecated
  (Set.mem_ofPred_eq); NormedSpace.isVonNBounded_iff takes the field explicitly;
  Convex.nullMeasurableSet takes the measure explicitly; Measure.measure_pos_of_nonempty_interior
  is in namespace MeasureTheory.Measure; pointwise smul of sets needs open scoped Pointwise;
  after fin_cases on Fin 2 close with simpa using a pre-proved coordinate fact; module proves
  vector identities with real coefficients (push_cast first for int casts); simp at hv on a big
  lattice term times out, use explicit rw [Int.cast_zero, zero_smul]; generalize big subterms
  before linarith; zero_le _ fails on ENNReal goals here, use bot_le; introduce points with
  obtain (q, hq) : exists q, q = ... to keep simp from unfolding them; when templating Lean from
  python use placeholders that are not substrings of identifiers.

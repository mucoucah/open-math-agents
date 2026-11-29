# Relay notes for Erdos1044.erdos_1044.variants.fixed_degree (prize: )


## Leg 2: codex  (15:14, 60 min, ended: max60)
File stats: proved lemmas 239, sorries 1, lines 7015 (was 133 / 1 / 3522)
Erdos1044 fixed_degree, relay leg 2. Preserve this self-contained partial. One sorry in fixedDegree_lower_disconnected. Original inherited proof restored from its 4.32 port, credited to @LorenzoLuccioli and Aristotle; @koolkao PR3188 credited for degrees 1,2.

21:12 UTC. Full6 compiled with zero errors and the single high-degree sorry. Further modules individually checked. fd1044/install.py assembles the submission; fd1044/test.sh NAME DEP... compiles an individual section.

Compiled results: fixedDegree_three (all cubics); fixedDegree_connected (wide ±1 fibre and variance), fixedDegree_no_inner_critical (Vandermonde Gram rigidity forces rotated model), fixedDegree_collinear, fixedDegree_lower_pow, fixedDegree_large_cluster, fixedDegree_small_variance, fixedDegree_high_multiplicity. fixedDegree_small_root handles a root of modulus ≤1/32 via a central disk and unit-radius reach. fixedDegree_reflection handles all centrally symmetric quartics, fixedDegree_orbit_inside handles cyclic symmetry when zero lies inside. fixedDegree_quartic_three_component, fixedDegree_quartic_close_pair and fixedDegree_quartic_wide_pair handle triples in one component, any pair separated by ≤1/4, or a common-component pair separated by ≥11/10.

Gap: n≥4, disconnected, interior critical point, noncollinear, no proper power or high-multiplicity root, every root modulus >1/32, no certified large disk or component diameter. The precise quartic remainder is fixedDegree_quartic_remaining: each pair is separated by >1/4, shared-component pairs have distance <11/10, and that component contains no third labelled root. All of these conditions are explicit in fixedDegree_lower_disconnected. The global infimum alone and the diameter of the whole disconnected set do not prove the assertion. CI rejects only for forbidden sorry. Do not claim the parent prize.

21:13 UTC. The final assembly includes fixedDegree_orbit_inside / fixedDegree_comp_power and fixedDegree_root_chord / fixedDegree_quartic_adjacent (two root distances <1 from one root settle the quartic). Rechecked CI: only forbidden sorry. New idea in fd1044/Constant.body: (r+x)(r+y) ≤ (1+r)(r+xy) for x,y∈[0,1] makes the same lower bound hold whenever the product of all root norms is ≤1/32.

21:14 UTC final: fd1044/full7.log confirms the 7015-line submitted file elaborates with no errors, with exactly one sorry. CI verdict rejected, sole reason forbidden sorry. Constant.body is scratch only; its result is not included in the verified submission.

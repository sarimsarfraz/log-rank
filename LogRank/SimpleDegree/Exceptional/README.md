# Exceptional groups from split octonions

[OctonionSpec.lean](OctonionSpec.lean) gives the precise input `LogRank.OctonionFactor S`. A group satisfying it is a central quotient of one of six explicit finite linear groups. This means there is a surjective homomorphism to \(S\) whose kernel lies in the center. The identity homomorphism is allowed.

[OctonionFactors.lean](OctonionFactors.lean) proves

```lean
LogRank.OctonionFactor.certificates :
  OctonionFactor S → ContainsLinear S ∧ ManySeparated S ∧ FewDifferences S

LogRank.OctonionFactor.structural :
  OctonionFactor S → StructuralFactor S
```

The statements make no simplicity or irreducibility assumption. The table gives the constants in \(\log |S|\le K\log^2(2d)\) for an ordinary faithful complex unitary representation of degree \(d\ge1\). All logarithms are natural. The names are in `LogRank.Exceptional`.

| Concrete group | Dimension over the defining field | Central quotient estimate | \(K\) |
|---|---:|---|---:|
| `splitG2 F` | 8 | `g2_cover` | 128 |
| `splitF4 F` | 27 | `f4_cover` | 1458 |
| `splitE6 F` | 27 | `e6_cover` | 1458 |
| `splitE7 F` | 56 | `e7_cover` | 6272 |
| `twistedE6 σ` | 27 | `twisted_e6_cover` | 2916 |
| `triality σ` | 8 | `triality_cover` | 384 |

Replace `_cover` by `_order` for the original group, by `_central_criteria` for the two combinatorial conclusions on a central quotient, or by `_criteria` for those conclusions on the original group.

## The common proof

Take \(k=F\) in the split cases and the fixed field of \(\sigma\) in the twisted cases. The embedding of \(\mathrm{SL}_3(k)\) acts on the two three-vector coordinates of a Zorn matrix by \(g\) and \((g^{-1})^{\mathsf T}\). [Dual.lean](Dual.lean) obtains covariance of the cross products from the three-by-three determinant identity. [Octonions.lean](Octonions.lean) verifies preservation of multiplication, norm, trace and conjugation. Applying the same action to each octonion coordinate preserves the Albert and Freudenthal tensors.

The fixed-field arguments in [Fixed.lean](Fixed.lean) and [Triality.lean](Triality.lean) use two or three traces to recover each element of \(F\). Thus \(|F|\le|k|^m\), with \(m=1,2,3\) as applicable. In dimension \(n\), counting all matrices bounds the order by \(|k|^{mn^2}\). [Transfer.lean](Transfer.lean) works with any linear group admitting such an embedding.

A unit transvection in the block survives every central quotient because it fails to commute with another element of the block. Diagonal matrices rescale its parameter by every nonzero element of \(k\). This gives \(|k|-1\) pairwise orthogonal translates and a separating family of the same cardinality. For the difference condition take all \(|k|\) transvections in that position. Every nonidentity difference is conjugate to the unit transvection. The resulting order constant is \(2mn^2\).

## Definition and verification boundaries

* [Zorn.lean](Zorn.lean) uses the full linear automorphism group of the split octonion product. The coordinate convention follows [Lopatin and Zubkov, §§2.1–2.2](https://msp.org/ant/2024/18-12/ant-v18-n12-p02-s.pdf#page=2).
* [AlbertModel.lean](AlbertModel.lean) uses the cubic determinant and its mixed coefficient on the space of three-by-three hermitian matrices. The unit stabilizer gives the split \(F_4\) model. Compare [Wilson's notes](https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/F4E6oct.html). [Cubic.lean](Cubic.lean) proves the expansion of the determinant on \(x+ty\) over every commutative ring. It also proves that when there is an element other than zero and one, preserving the determinant values suffices. In order two the definition retains both mixed coefficients explicitly.
* The twisted \(E_6\) model also preserves \(T(x,\sigma y)\), where \(T\) is the Albert trace pairing and \(\sigma\) acts entrywise. The factor predicate requires a nonidentity field involution. For the geometric background see [Garibaldi and Petersson on outer type E₆, §4](https://arxiv.org/pdf/math/0511229#page=12).
* [TrialityModel.lean](TrialityModel.lean) uses the norm and the twisted para-Cayley product \(\overline{\sigma x}\,\overline{\sigma^2 y}\), with a field automorphism of order three. See [Knus and Tignol, §2](https://www.math.uni-bielefeld.de/lag/man/540.pdf#page=3).
* [Freudenthal.lean](Freudenthal.lean) uses the alternating form and an integral expression for the four-linear form of [Garibaldi, Petersson and Racine, §16](https://doi.org/10.1017/fms.2023.7). [Polar.lean](Polar.lean) proves \(4\Psi=\operatorname{pol}_4(q)+2\sum\Phi_i\) over any commutative ring, in particular over the integers. The definition expands each paired term before reduction, using \(((L+R)(L'+R')+(L-R)(L'-R'))/2=LL'+RR'\). It never divides by two in the defining field.

These sources identify the intended conventions. All group bounds above are proved directly for the displayed subgroups. The Lean development does not invoke a classification of finite simple groups, certify simplicity, compute the centers or prove equivalences with unrelated presentations such as a supplied abstract Chevalley group. Connecting an abstract input group to one of the six models still requires an appropriate central quotient map. The general claim that every nonabelian finite simple group meets a structural alternative remains separate.

REPORT:

**No counterexample exists among the height lifts of \(t\chi(t)\) at \(p=11\) or \(13\).** With \(m=(p+3)/2\) planar slopes and \(k\) unsplit slopes, the full direction count satisfies \(d\ge k+2(m-k)=2m-k\). Thus every lift with \(d\le p\) must survive at least one unsplit-slope triple.

| \(p\) | Triples tested | Triples of pinned nullity \(0,1,2\) | Distinct nonplanar survivors up to scaling | Directions : number of survivors |
|---:|---:|---:|---:|---|
| 11 | 35 | 25, 10, 0 | 1 | 17: 1 |
| 13 | 56 | 36, 18, 2 | 27 | 20: 1; 26: 6; 32: 16; 38: 4 |

I subtracted an affine height to pin \(h(0)=h(1)=h(2)=0\). Those base points are noncollinear, so a nonzero pinned height certifies nonplanarity. For each triple, I row-reduced the chord equations over \(\mathbb F_p\), enumerated its nonzero kernel vectors up to scaling, and counted the distinct normalized directions \((1,\Delta(t\chi(t))/\Delta t,\Delta h/\Delta t)\). Heights surviving several triples were counted once.

The minimum **among triple survivors** has a simple representative at both primes: lift only the origin, taking \(h(0)=1\) and \(h(t)=0\) otherwise. Every mixed slope stays unsplit. Each slope \(s=\pm1\) has height slopes \(0\) and \(-1/t\) for the \((p-1)/2\) values with \(\chi(t)=s\). This gives exactly \((3p+1)/2\) directions: **17 and 20**, respectively. All lifts outside the triple search already have \(d\ge p+1\).

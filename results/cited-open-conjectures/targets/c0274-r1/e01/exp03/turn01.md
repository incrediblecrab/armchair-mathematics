```python
from pathlib import Path
from itertools import combinations
from math import gcd
from functools import reduce
from time import monotonic
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from random import Random

print("Local catalogue candidates:", sorted(str(p) for p in Path(".").glob("*")
      if any(s in p.name.lower() for s in ("catalog", "matroid", "om-4", "om4", "chiro"))))
# Offline fallback: discover a uniform OM(4,8) seed and certify its
# nonrealizability rather than guessing a catalogue number.
B = list(combinations(range(1, 9), 4))
index = {b:i for i,b in enumerate(B)}
def bracket(seq):
    return index[tuple(sorted(seq))], (-1)**sum(x > y for i,x in enumerate(seq) for y in seq[i+1:])

terms, signs, labels = [], [], []
for S in combinations(range(1, 9), 2):
    for a,b,c,d in combinations(sorted(set(range(1,9))-set(S)), 4):
        row, sg = [], []
        for u,v,w,x,h in [(a,b,c,d,1), (a,c,b,d,-1), (a,d,b,c,1)]:
            j,s = bracket(S+(u,v))
            k,t = bracket(S+(w,x))
            row.append([j,k])
            sg.append(h*s*t)
        terms.append(row)
        signs.append(sg)
        labels.append(S+(a,b,c,d))
terms, signs = np.array(terms), np.array(signs)
rownums = np.arange(len(terms))
rng = Random(48671)
chi = np.ones(70, dtype=np.int8)
seen = set()
clock = monotonic()
for step in range(100000):
    sg = signs * chi[terms[:,:,0]] * chi[terms[:,:,1]]
    assert np.all(abs(sg.sum(axis=1)) == 1)
    odd = np.argmax(sg != sg.sum(axis=1)[:,None], axis=1)
    if step % 11 == 0 and chi.tobytes() not in seen:
        seen.add(chi.tobytes())
        # For a real representation the minority term has larger absolute
        # value than either majority term. Use logs of absolute brackets.
        win = np.repeat(terms[rownums,odd], 2, axis=0)
        lose = terms[(np.arange(3)[None,:] != odd[:,None])].reshape(-1,2)
        cols = np.column_stack((win,lose)).ravel()
        A = csr_matrix((np.tile([1,1,-1,-1],len(win)),
                        (np.repeat(np.arange(len(win)),4),cols)), shape=(len(win),70))
        lp = linprog(np.zeros(70), A_ub=-A, b_ub=-np.ones(len(win)),
                     bounds=(None,None), method="highs")
        if lp.status == 2:
            # Independently certify the LP diagnosis over the integers.
            from scipy.sparse import vstack
            eq = vstack((A.T, csr_matrix(np.ones((1,len(win))))))
            cert = linprog(np.ones(len(win)), A_eq=eq, b_eq=np.r_[np.zeros(70),1],
                           bounds=(0,None), method="highs")
            assert cert.success
            ids = np.flatnonzero(cert.x > 1e-8)
            ker = sp.Matrix(A[ids,:].toarray().T).nullspace()
            assert len(ker) == 1
            q = ker[0]
            m = sp.ilcm(*[v.q for v in q])
            coeff = [int(m*v) for v in q]
            coeff = [v*(1 if coeff[0]>0 else -1)//reduce(gcd,map(abs,coeff)) for v in coeff]
            assert min(coeff)>0 and not np.any(A[ids,:].T @ np.array(coeff))
            print("step",step,"checked",len(seen))
            print("seed in lexicographic 4-subset order:", ''.join('+' if s>0 else '-' for s in chi))
            print("strict inequalities (multiplicity, larger bracket indices, smaller bracket indices); indices zero-based:")
            print([(v,win[i].tolist(),lose[i].tolist()) for v,i in zip(coeff,ids)])
            break
        assert lp.success, lp.message
    blocked = set(terms[rownums,odd].ravel().tolist())
    flip = rng.choice([j for j in range(70) if j not in blocked])
    chi[flip] *= -1
    if monotonic()-clock > 245:
        print("Time limit; tested",len(seen),"seeds without a certificate.")
        break
```

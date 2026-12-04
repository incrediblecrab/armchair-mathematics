```python
from collections import Counter
from ctypes import CDLL, c_char_p, c_void_p
from ctypes.util import find_library
from itertools import combinations
from math import gcd
import numpy as np

# Eliminate u by size equality. All expressions are integer linear forms
# in (a,b,h,r,s,t,x,y,v), where v=y+z-x is a unimodular change of coordinates.
a,b,h,r,s,t,x,y,v = np.eye(9, dtype=np.int64)
O = 0*a
u = 3*(a+b+2*h)-2*r-s-t
q,d,k,z = r-a-2*h,a+b+3*h-r,s-a,x-y+v
inner,outer = (a+2*h,a+h,a,O,O),(r,r,s,t,u)
rows = [(q,O,O),(h,q,O),(x,y,k-x-y),
        (d-x,z,t-d+x-z),(O,d-y-z,u-d+y+z)]
assert all(np.array_equal(sum(row),out-inn) for row,out,inn in zip(rows,outer,inner))
assert all(np.array_equal(sum(row[j] for row in rows),m)
           for j,m in enumerate((b+2*h,b+h,b)))

slacks = [a,b,h,q,k,r-s,s-t,t-u,u]
prior = [O,O,O]
for i,row in enumerate(rows):
    slacks.extend(row)
    for j in (0,1):
        slacks.append(prior[j]-prior[j+1]-row[j+1])  # ballot at worst prefix
    if i:
        for j in range(3):
            slacks.append(inner[i-1]+sum(rows[i-1][:j])
                          -inner[i]-sum(row[:j+1]))   # strict columns
    prior = [p+n for p,n in zip(prior,row)]

def primitive(e):
    g = gcd(*map(int,e)) or 1
    return tuple(int(k)//g for k in e)

E = np.array(sorted({primitive(e) for e in slacks if e.any()}))
B,A = E[:,:6],-E[:,6:]  # A.(x,y,v) <= B.(a,b,h,r,s,t)
names = ('a','b','h','r','s','t')
def lin(coefs):
    terms = []
    for c,n in zip(coefs,names):
        if not c:
            continue
        atom = n if abs(c)==1 else f'(* {abs(c)} {n})'
        terms.append(atom if c>0 else f'(- {atom})')
    return '0' if not terms else terms[0] if len(terms)==1 else '(+ '+' '.join(terms)+')'

# For every basis I with determinant magnitude D>1, Cramer's rule gives
# the candidate vertex N.p/D. Ask whether it is feasible AND nonintegral
# for ANY integer parameters p, with no bound or symmetry restriction.
hist, trivial, jobs = Counter(), Counter(), []
for I in combinations(np.flatnonzero(A.any(axis=1)),3):
    i,j,k0 = I
    adj = np.column_stack((np.cross(A[j],A[k0]),np.cross(A[k0],A[i]),np.cross(A[i],A[j])))
    det = int(A[i] @ adj[:,0])
    D = abs(det)
    if not D:
        continue
    hist[D] += 1
    if D == 1:
        continue
    N = (1 if det>0 else -1)*(adj @ B[list(I)])
    residues = sorted({tuple(map(int,row % D)) for row in N if (row % D).any()})
    if not residues:
        trivial[D] += 1
        continue
    G = sorted({primitive(e) for e in D*B-A@N if e.any()})
    feasible = '\n'.join(f'(assert (>= {lin(g)} 0))' for g in G)
    bad = ' '.join(f'(not (= (mod {lin(e)} {D}) 0))' for e in residues)
    jobs.append((I,D,N,feasible+f'\n(assert (or {bad}))\n'))

lib = CDLL(find_library('z3'))
for name,types,result in [
    ('Z3_mk_config',[],c_void_p),('Z3_mk_context',[c_void_p],c_void_p),
    ('Z3_eval_smtlib2_string',[c_void_p,c_char_p],c_char_p),
    ('Z3_del_context',[c_void_p],None),('Z3_del_config',[c_void_p],None)]:
    fn = getattr(lib,name)
    fn.argtypes,fn.restype = types,result
def solve(text):
    cfg = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(cfg)
    try:
        return lib.Z3_eval_smtlib2_string(ctx,text.encode()).decode().strip()
    finally:
        lib.Z3_del_context(ctx)
        lib.Z3_del_config(cfg)

header = '(set-logic QF_LIA)\n' + ''.join(f'(declare-const {n} Int)\n' for n in names)
queries = ''.join('(push 1)\n'+body+'(check-sat)\n(pop 1)\n' for _,_,_,body in jobs)
answers = solve(header+queries).splitlines()
assert len(answers)==len(jobs), answers
print("distinct nonzero LR/shape inequalities:", len(E))
print("independent bases by |det|:",sorted(hist.items()))
print("automatically integral numerator matrices for |det|>1:",sorted(trivial.items()))
print("exact feasibility of remaining nonintegral vertices:",
      sorted(Counter((job[1],ans) for job,ans in zip(jobs,answers)).items()))
for (I,D,N,body),ans in zip(jobs,answers):
    if ans=='sat':
        print("first fractional witness; basis, denominator, numerator matrix:",I,D,N.tolist())
        print(solve(header+body+'(check-sat)\n(get-value (a b h r s t))'))
        break
```

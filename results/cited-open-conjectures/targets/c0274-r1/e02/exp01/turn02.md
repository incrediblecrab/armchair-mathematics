```python
from itertools import combinations as C, permutations, product
from fractions import Fraction
from math import lcm
from time import monotonic
from pathlib import Path
import numpy as np
from pysat.solvers import Minisat22
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

start = monotonic()
print("Prior data in working directory:", sorted(f.name for f in Path(".").iterdir())[:60], flush=True)

example = "++++++++++----++++++-+-++--++++-+--+++++-+-++-++++-++--++----+--+-----"
known = sum((c == "-") << j for j,c in enumerate(example))
bases, index, look, gauge, rel = {}, {}, {}, {}, {}
for n in range(5,9):
    bases[n] = list(C(range(n),4))
    index[n] = {b:i for i,b in enumerate(bases[n])}
    lk = {}
    for j,b in enumerate(bases[n]):
        for a in permutations(b):
            lk[a] = (1 << j, sum(u>v for i,u in enumerate(a) for v in a[i+1:]) % 2)
    look[n] = lk
    full = (1 << len(bases[n]))-1
    flip = [sum(1 << j for j,b in enumerate(bases[n]) if i in b) for i in range(n)]
    gauge[n] = [(1 << index[n][tuple(i for i in range(5) if i!=k)], full ^ flip[k])
                for k in range(5)] + [(1 << index[n][(0,1,2,k)], flip[k]) for k in range(5,n)]
    rr = []
    for a,b in C(range(n),2):
        for c,d,e,f in C([u for u in range(n) if u not in (a,b)],4):
            row = []
            for u,v,w,z,sgn in ((c,d,e,f,0),(c,e,d,f,1),(c,f,d,e,0)):
                m,h = lk[a,b,u,v]
                q,k = lk[a,b,w,z]
                row.append((m.bit_length()-1,q.bit_length()-1,h^k^sgn))
            rr.append(row)
    rel[n] = rr

def norm(x,n):
    for bit,mask in gauge[n]:
        if x & bit:
            x ^= mask
    return x

def image(x,n,order):
    lk = look[n]
    y = 0
    for j,t in enumerate(C(order,4)):
        mask,h = lk[t]
        if bool(x & mask) != h:
            y |= 1 << j
    return norm(y,len(order))

def deletion_dictionary(old,n):
    out = {}
    perms = [(p,tuple(p.index(i) for i in range(n))) for p in permutations(range(n))]
    for j,x in enumerate(old):
        for p,q in perms:
            k = image(x,n,p)
            if k not in out:
                out[k] = (j,[])
            assert out[k][0] == j
            out[k][1].append(q)
    return out

def clauses(n):
    out = []
    for rr in rel[n]:
        js = [i for j,k,h in rr for i in (j,k)]
        for eq,*bits in product((0,1), repeat=4):
            vals = [v for bit,(_,_,h) in zip(bits,rr) for v in (bit, bit^eq^h)]
            out.append([-(j+1) if v else j+1 for j,v in zip(js,vals)])
    return out

def extend(old,n):
    table = deletion_dictionary(old,n-1)
    cnf = clauses(n)
    ob = [index[n][b] for b in bases[n-1]]
    new = [i for i,b in enumerate(bases[n]) if n-1 in b]
    sols = []
    for x in old:
        s = Minisat22(bootstrap_with=cnf)
        for k,j in enumerate(ob):
            s.add_clause([j+1 if (x >> k)&1 else -(j+1)])
        s.add_clause([-(index[n][(0,1,2,n-1)]+1)])
        sols.append(s)
    orders = [tuple(i for i in range(n) if i!=d) for d in range(n)]
    if n == 8:
        j,qs = table[image(known,n,orders[-1])]
        knownid = (j,image(known,n,qs[0]+(n-1,)))
    else:
        knownid = None
    reps = []
    foundknown = 0
    for sidx,s in enumerate(sols):
        while s.solve():
            x = sum(1 << (i-1) for i in s.get_model() if i>0)
            images = set()
            for d,order in enumerate(orders):
                j,qs = table[image(x,n,order)]
                for q in qs:
                    y = image(x,n,tuple(order[k] for k in q)+(d,))
                    images.add((j,y))
            assert (sidx,x) in images
            if knownid in images:
                reps.append(known)
                foundknown += 1
            else:
                reps.append(x)
            for j,y in images:
                sols[j].add_clause([-(k+1) if (y >> k)&1 else k+1 for k in new])
    for s in sols:
        s.delete()
    assert n != 8 or foundknown == 1
    print("n, classes, seconds:",n,len(reps),round(monotonic()-start,1),flush=True)
    return reps

reps = [0]
for n,expected in [(6,None),(7,11),(8,2628)]:
    reps = extend(reps,n)
    assert expected is None or len(reps)==expected

def signs(x):
    return "".join("-" if (x >> j)&1 else "+" for j in range(70))

# Save a computed dataset in case a later run needs to resume the LP screen.
import tempfile
with tempfile.NamedTemporaryFile(mode="w", prefix="om48-", suffix=".txt", dir=".", delete=False) as out:
    out.write("\n".join(map(signs,reps))+"\n")
    print("Catalogue file:",Path(out.name).name,flush=True)

R = np.array(rel[8],dtype=int)
I,J,H = [R[:,:,i] for i in range(3)]
qq = np.arange(len(R))
indices = np.arange(70)
rowids = np.repeat(np.arange(2*len(R)),4)
vals = np.tile([1,1,-1,-1],2*len(R))
minusone = -np.ones(2*len(R))
# A realization would give A log|brackets| < 0: the odd signed
# GP term has magnitude strictly larger than each of the other two.
bad = []
for k,x in enumerate(reps):
    b = np.array([(x>>i)&1 for i in indices.tolist()],dtype=int)
    h = b[I]^b[J]^H
    numneg = h.sum(axis=1)
    assert np.all((numneg==1)|(numneg==2))
    t = (h == (numneg==1)[:,None]).argmax(axis=1)
    a = (t+1)%3
    c = (t+2)%3
    col = np.column_stack((I[qq,a],J[qq,a],I[qq,t],J[qq,t],
                           I[qq,c],J[qq,c],I[qq,t],J[qq,t])).ravel()
    A = csr_matrix((vals,(rowids,col)),shape=(len(minusone),70))
    res = linprog(np.zeros(70),A_ub=A,b_ub=minusone,bounds=(None,None),method="highs")
    if res.success:
        z = np.rint(res.x*100).astype(np.int64)
        assert np.all(A@z < 0)
    else:
        assert res.status == 2, res.message
        eq = vstack((A.T,csr_matrix(np.ones((1,A.shape[0])))),format="csr")
        cert = linprog(np.ones(A.shape[0]),A_eq=eq,b_eq=np.r_[np.zeros(70),1],
                       bounds=(0,None),method="highs")
        assert cert.success
        coeff = [Fraction(float(t)).limit_denominator(10**6) for t in cert.x]
        den = lcm(*(v.denominator for v in coeff))
        v = [int(f*den) for f in coeff]
        assert min(v)>=0 and max(v)>0
        assert all(sum(v[i]*int(A[i,j]) for i in np.flatnonzero(v))==0 for j in range(70))
        bad.append(x)
        print("certified seed",len(bad),signs(x),flush=True)
    if k%500==499:
        print("screened",k+1,"seconds",round(monotonic()-start,1),flush=True)
assert len(bad)==24 and known in bad
print("Complete:",len(bad),"certified nonrealizable classes;",round(monotonic()-start,1),"seconds")
```

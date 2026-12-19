```python
from itertools import product
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

def masks(i, j):
    ans = []
    for bits in product(range(2), repeat=j-i+1):
        s = (0,)*(i-1) + bits + (0,)*(7-j)
        if all((s[k-1] <= s[k] if k % 2 else s[k-1] >= s[k])
               for k in range(i, j)):
            ans.append(s)
    return ans

def short_terms(kind, b):
    # Keys before translation: e2,e4,e6, e1+e3,e3+e5,e5+e7.
    terms = Counter()
    if kind == "Z":
        tail = [(s, 1) for s in masks(3, 6)]
    else:
        tail = [((0,0,t,h,0,0,0), comb(b,h)*comb(h,t))
                for h in range(b+1) for t in range(h+1)]
    for s in masks(2, 5):
        for t, w in tail:
            e = tuple(x+y for x,y in zip(s,t))
            terms[e[1],e[3],e[5],e[0]+e[2],e[2]+e[4],e[4]+e[6]] += w
    groups = defaultdict(list)
    for k,w in terms.items():
        groups[k[:3]].append((*k[3:],w))
    return groups

@lru_cache(maxsize=2000)
def long_slab(a,l,c,r):
    # Choose the c labels at vertex 4. If i labels are used at 3,
    # choose them among c and complete the l labels at 2 around them.
    # The analogous choices on the right are independent given vertex 4.
    A, B = min(c,l), min(c,r)
    f = np.zeros((l+A+1,A+B+1,r+B+1), dtype=np.int64)
    ends = np.outer([comb(l,h) for h in range(l+1)],
                    [comb(r,h) for h in range(r+1)]) * comb(a,c)
    for i in range(A+1):
        left = comb(c,i)*comb(a-i,l-i)
        for j in range(B+1):
            w = left*comb(c,j)*comb(a-j,r-j)
            f[i:i+l+1,i+j,j:j+r+1] += w*ends
    return f

def run(kind,a,b=1):
    groups = short_terms(kind,b)
    total_expected = len(masks(1,7))**a * sum(w for g in groups.values() for *_,w in g)
    assert total_expected < 2**63
    d = tuple(a + int(2<=i<=5) +
              (int(3<=i<=6) if kind=="Z" else b*int(3<=i<=4))
              for i in range(1,8))
    _,d2,_,d4,_,d6,_ = d
    dims = tuple(d[k]+d[k+2]+1 for k in (0,2,4))
    mass = slices = triples = 0
    best, witness = None, None
    for l,c,r in product(range(d2+1), range(d4+1), range(d6+1)):
        f = np.zeros(dims,dtype=np.int64)
        for (dl,dc,dr), shifts in groups.items():
            ll,cc,rr = l-dl,c-dc,r-dr
            if min(ll,cc,rr)<0 or max(ll,cc,rr)>a:
                continue
            g = long_slab(a,ll,cc,rr)
            x,y,z = g.shape
            for u,v,w,k in shifts:
                f[u:u+x,v:v+y,w:w+z] += g*k
        mass += int(f.sum())
        for axis in range(3):
            p = np.moveaxis(f,axis,-1)
            nz = p!=0
            starts = nz[...,0].astype(int) + np.count_nonzero(nz[...,1:] & ~nz[...,:-1],axis=-1)
            slices += int(np.count_nonzero(starts))
            gap = np.any(starts>1)
            inside = nz[...,:-2] & nz[...,2:]
            triples += int(np.count_nonzero(inside))
            if not (inside.any() or gap):
                continue
            # 1000*B^2 is formed exactly, including for large coefficients.
            pp = p if int(p.max()) <= 96_038_388 else p.astype(object)
            left, mid, right = pp[...,:-2], pp[...,1:-1], pp[...,2:]
            den = left*right
            fail = (mid*mid < den)
            if gap or fail.any():
                if gap:
                    ix = tuple(np.argwhere(starts>1)[0])
                else:
                    ix = tuple(np.argwhere(fail)[0][:-1])
                row = list(map(int,p[ix]))
                print("CANDIDATE",kind,a,b,"direction",2*axis+2,
                      "sink counts",(l,c,r),"other pair sums",ix,
                      "q starts",-d[2*axis+1],"row",row,"d",d,flush=True)
                return False
            if inside.any():
                scores = (1000*mid[inside]**2)//den[inside]
                i = int(np.argmin(scores))
                score = int(scores[i])
                if best is None or score<best:
                    best = score
                    ix = tuple(int(k[i]) for k in np.nonzero(inside))
                    abc = tuple(map(int,p[ix[:-1]][ix[-1]:ix[-1]+3]))
                    witness = (2*axis+2,(l,c,r),ix[:-1],ix[-1]+1-d[2*axis+1],abc)
    assert mass == total_expected, (mass,total_expected)
    print(kind,a,b,"slices",slices,"interior triples",triples,
          "min floor(1000*B^2/AC)",best,"example",witness,flush=True)
    return True

t0 = monotonic()
def main():
    for a in range(1,10):
        if not run("Z",a): return
    for a in range(1,6):
        for b in (1,2,4,8):
            if monotonic()-t0 > 250: return
            if not run("N",a,b): return
main()
```

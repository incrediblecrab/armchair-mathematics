```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
from time import monotonic

# Certify completeness of the profile enumeration independently of the
# orbit recursion. D and fourteen elementary polymatroid inequalities
# are the integral coordinates dual to these fifteen generators.
A=(1,2,4,8,5,9,6,10,7,11,15)
V=tuple(0 if not J else 2 if J.bit_count()==1 else
        3 if J.bit_count()==2 and J!=12 else 4 for J in range(16))
def uniform(k,S):
    return tuple(min(k,(J&S).bit_count()) for J in range(16))
basis=(V,uniform(3,15),uniform(2,14),uniform(2,13),
       *(uniform(1,S) for S in A))
def deficit(f,a,b,c,d):
    return (f[a]+f[b]+f[c|d]+f[a|b|c]+f[a|b|d]
            -f[a|b]-f[a|c]-f[a|d]-f[b|c]-f[b|d])
def coords(f):
    def mi(a,b,K):
        return f[K|a]+f[K|b]-f[K]-f[K|a|b]
    return (deficit(f,1,2,4,8),mi(1,2,12),mi(4,8,2),mi(4,8,1),
            *(f[15]-f[15^a] for a in (1,2,4,8)),
            mi(1,4,2),mi(1,8,2),mi(2,4,1),mi(2,8,1),
            mi(1,2,8),mi(1,2,4),mi(4,8,0))
for k,f in enumerate(basis):
    assert coords(f)==tuple(int(j==k) for j in range(15))
    assert all(f[a]<=f[a|b] and f[a]+f[b]>=f[a|b]+f[a&b]
               for a in range(16) for b in range(16))
    for p in permutations((1,2,4,8)):
        if set(p[:2])!={1,2}:
            assert deficit(f,*p)<=0
print("Integral dual coordinates verified; no other distinguished pair can violate Ingleton.")

def perm(J,h):
    if h&1: J=(J&12)|((J&1)<<1)|((J&2)>>1)
    if h&2: J=(J&3)|((J&4)<<1)|((J&8)>>1)
    return J
P=[[A.index(perm(a,h)) for a in A] for h in range(4)]
def fixed_count(rem,h):
    # w has weight 3, i and j have weight 2, and the 11 atoms have weight 1.
    sigma=[0,2 if h&1 else 1,1 if h&1 else 2]+[3+k for k in P[h]]
    weights=(3,2,2)+(1,)*11
    seen=set()
    dp=[1]+[0]*rem
    for k in range(14):
        if k in seen: continue
        j=k
        step=0
        while j not in seen:
            seen.add(j)
            step+=weights[j]
            j=sigma[j]
        for z in range(step,rem+1): dp[z]+=dp[z-step]
    return dp[-1]
orbits={}
for D in (1,2,3):
    fix=tuple(fixed_count(14-4*D,h) for h in range(4))
    assert sum(fix)%4==0
    orbits[D]=sum(fix)//4
    print("D",D,"fixed counts",fix,"S4 orbits",orbits[D],
          "labelled profiles over all six orientations",6*fix[0],flush=True)

# Complete the same quantitative test on the six D=1 profiles omitted
# for distinct proper triple ranks, and on every D>=2 profile. This
# avoids relying on the earlier research log for any rank-14 D>0 case.
def additional_profiles():
    for D in (1,2,3):
        rem=14-4*D
        for w in range(rem//3+1):
            t=rem-3*w
            for i in range(t//4+1):
                for j in range(i,t//2-i+1):
                    left=t-2*(i+j)
                    if D==1 and left!=10: continue
                    if D==1:
                        vectors=(p+(0,)*7 for p in permutations((1,2,3,4)))
                    else:
                        def vectors_gen():
                            for L in combinations_with_replacement(range(11),left):
                                v=[0]*11
                                for a in L: v[a]+=1
                                yield tuple(v)
                        vectors=vectors_gen()
                    for v in vectors:
                        if any(tuple(v[k] for k in P[h])<v for h in
                               ((1,2,3) if i==j else (2,))): continue
                        coeff=(D,w,i,j)+v
                        f=tuple(sum(a*g[J] for a,g in zip(coeff,basis)) for J in range(16))
                        assert f[15]==14 and coords(f)==coeff
                        yield D,f

B=1<<160
Q=[1,1]
for h in range(2,15): Q.append(Q[-1]-B*Q[-2])
blocks=[tuple(b for b in range(4) if T>>b&1) for T in range(16)]
def shifted_coefficients(f):
    tr=defaultdict(list)
    for J in range(1,16):
        for I in range(J):
            if I&~J: continue
            R=J^I
            bs=blocks[R]
            tests=[(tuple(bs.index(b) for b in blocks[T]), f[I|T]-f[I])
                   for T in range(1,16) if not T&~R and T.bit_count()>=2]
            groups=defaultdict(list)
            for d in product(*(range(f[I|(1<<b)]-f[I]) for b in bs)):
                if all(sum(d[j] for j in js)<cap for js,cap in tests):
                    groups[sum(d)].append(sum(k<<(4*b) for b,k in zip(bs,d)))
            if groups: tr[J].append((I,groups))
    @lru_cache(None)
    def val(J,q):
        if J==q==0: return {0:1}
        dual=int(J==15)
        out=defaultdict(int)
        for l in range(q):
            h=q-l
            mult=(-1 if h%2==0 else 1)*comb(q,l)*Q[h-dual]
            for e,z in val(J,l).items(): out[e]+=mult*z
        for I,groups in tr[J]:
            for k,ds in groups.items():
                inner=defaultdict(int)
                for l in range(q+1):
                    h=f[J]-f[I]+q-k-l
                    assert h>0
                    mult=(-1 if h%2==0 else 1)*comb(q,l)*Q[h-dual]
                    for e,z in val(I,k+l).items(): inner[e]+=mult*z
                for d in ds:
                    for e,z in inner.items(): out[d|e]+=z
        return dict(out)
    C=val(15,0)
    val.cache_clear()
    for b in range(4):
        sh=4*b
        s=f[1<<b]
        bi=[comb(s,k) for k in range(s+1)]
        out=defaultdict(int)
        for e,z in C.items():
            for k in range(((e>>sh)&15)+1):
                out[e-(k<<sh)]+=bi[k]*z
        C=out
    # Shifted coefficients are finite differences of order <=13 on
    # specializations with <=69 elements. The number of maximal flags
    # bounds each specialized gamma coefficient by 69^14.
    assert 2**13*69**14<B//2 and C[0]
    return C

pts=((0,1),(1,1024),(1,60),(1,12),(2,7),(15,13),(1,0))
rows=[tuple((-1)**i*(-p)**j*q**(6-j) for j in range(7))
      for i,(p,q) in enumerate(pts)]
def unpack(z):
    g=[]
    for j in range(7):
        a=(z+B//2)%B-B//2
        g.append(a)
        z=(z-a)//B
    assert z==0
    return g

start=monotonic()
done=Counter()
terms=Counter()
mins={}
for D,f in additional_profiles():
    C=shifted_coefficients(f)
    terms[D]+=sum(bool(z) for z in C.values())
    for z in set(C.values())-{0}:
        g=unpack(z)
        v=tuple(sum(a*b for a,b in zip(g,row)) for row in rows)
        if min(v)<0 or (z==C[0] and min(v)==0):
            print("Common separator inconclusive, not a counterexample:",D,f,g,v,flush=True)
            raise SystemExit
        mins[D]=tuple(map(min,zip(mins[D],v))) if D in mins else v
    done[D]+=1
for D in (1,2,3):
    assert done[D]==orbits[D]-(84569 if D==1 else 0)
    print("D",D,"additional all-size certificates",done[D],
          "nonzero coefficient polynomials",terms[D],
          "exact oriented numerator minima",mins[D])
print("Total rank-14 D>0 orbits certified at the same separators:",84569+sum(done.values()),
      "total nonzero coefficient polynomials:",93305680+sum(terms.values()),
      "additional batch seconds:",round(monotonic()-start,1))
```

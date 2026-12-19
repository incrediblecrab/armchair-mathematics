```python
from itertools import combinations as C, combinations_with_replacement
from collections import Counter
from functools import reduce, lru_cache
from math import gcd, prod, isqrt

def mask(s):
    return sum(1 << i for i in s)

def boundary_cases():
    shapes = [(0,1,2,3),(0,1,3,4),(0,1,4,5),(0,2,3,5),(0,1,5,6),
              (0,1,2,4,7),(0,1,2,5,7),(0,1,3,7,8),(0,1,4,7,8),(0,13,24,33,49)]
    forbidden = {mask(h+d*i for i in t) for s in shapes
                 for t in (s, tuple(s[-1]-i for i in s))
                 for d in range(1,55//s[-1]+1) for h in range(56-d*s[-1])}
    caps = {4:3,5:4,6:4,7:4,8:4,10:4,12:5,15:5,22:6,26:7,35:8,40:9,51:10,52:11}
    wins = [(mask(range(h,h+n*d,d)),k) for n,k in caps.items()
            for d in range(1,55//(n-1)+1) for h in range(56-(n-1)*d)]
    blocks = sorted(s for k in (3,4) for s in C(range(5),k) if 0 in s
                    and not any(set(range(j,j+4)) <= set(s) for j in (0,1)))
    out = []
    for a,b in combinations_with_replacement(blocks,2):
        B = tuple(sorted(set(a) | {55-i for i in b}))
        m = mask(B)
        avail = m | mask(range(5,51))
        if not any(m&v == v for v in forbidden) and not any(
                (m&w).bit_count()>k or (avail&~w).bit_count()+k<13 for w,k in wins):
            out.append(B)
    assert len(out)==32
    return out

@lru_cache(None)
def fac(n):
    n=abs(n)
    assert n
    ans={}
    d=2
    while d*d<=n:
        while n%d==0:
            ans[d]=ans.get(d,0)+1
            n//=d
        d=3 if d==2 else d+2
    if n>1: ans[n]=1
    return ans

def model(S):
    choices=[]
    for s in S:
        ds=[i-s for i in S if i!=s]
        L=prod(ds)
        r=[-L//d for d in ds]
        c=prod(p**(k//2) for p,k in fac(reduce(gcd,r)).items())
        r=tuple(v//(c*c) for v in r)
        choices.append((max(map(abs,r)),s,r,L,c))
    _,s,r,L,c=min(choices)
    y=L*L//c**5
    assert y*y==prod(-v for v in r)
    return s,r,L,c,y

def ins(b,x):
    while x:
        k=x.bit_length()-1
        if k not in b:
            b[k]=x
            return
        x^=b[k]

def loc(x,p):
    if p==-1: return int(x<0)
    assert x
    v=0
    while x%p==0:
        v^=1
        x//=p
    if p==2: return v | ((x%4//2)<<1) | (int(x%8 in (3,5))<<2)
    return v | (int(pow(x%p,(p-1)//2,p)!=1)<<1)

def dual(a,p):
    if p==-1: return a
    if p==2: return (a>>2) | (a&2) | ((a&1)<<2)
    return ((a>>1)^((a&1)*(p%4//2))) | ((a&1)<<1)

def descent(S):
    s,r,L,c,y=model(S)
    diffs=[fac(a-b) for j,a in enumerate(r) for b in r[:j]]
    G=[-1]+sorted({2}.union(*diffs))
    n=len(G)
    H={}
    dims=[]
    tors=[tuple(a-b if a!=b else prod(a-z for z in r if a!=z) for b in r) for a in r]
    for p in G:
        w=1 if p==-1 else (3 if p==2 else 2)
        target=2*w
        A={}
        def add(vals):
            row=[loc(x,p) for x in vals]
            if not reduce(int.__xor__,row,0):
                ins(A,sum(z<<(j*w) for j,z in enumerate(row)))
        for v in tors+[tuple(-z for z in r)]:
            add(v)
        if p==-1:
            for a in sorted(r)[::2]:
                add([1 if b<=a else -1 for b in r])
        elif len(A)<target:
            def fill():
                for k in range(max(d.get(p,0) for d in diffs)+(8 if p==2 else 3)):
                    for a in r:
                        for u in (range(1,16,2) if p==2 else range(1,p)):
                            x=a+p**k*u
                            if x not in r: add([x-b for b in r])
                            if len(A)==target: return
            fill()
        assert len(A)<=target
        dims.append(len(A))
        g=[loc(a,p) for a in G]
        for v in A.values():
            h=[dual((v>>(w*j))% (1<<w),p) for j in range(5)]
            ins(H,sum((((h[j]^h[4]) & t).bit_count()%2)<<(n*j+i)
                      for j in range(4) for i,t in enumerate(g)))
    ub=4*n-len(H)-4
    assert ub>=0
    return ub,G,dims,len(H)

cases=boundary_cases()
freq=Counter(S for B in cases for S in C(B,6))
base={0,1,4,19,29,33,38,46,52,53,55}
named=[tuple(sorted(base|{i,j})) for i in (8,12) for j in (30,39)]
U=(0,3,5,10,14,17,28,33,39,48,54,55,56)
ranks={s:descent(s) for s in freq}
print("Boundary sextet upper bounds:", sorted(Counter(v[0] for v in ranks.values()).items()))
print("Boundary cases with rank <= 1:",sum(any(ranks[s][0]<=1 for s in C(B,6)) for B in cases),"/",len(cases))
for s in sorted((s for s in freq if ranks[s][0]<=1),key=lambda s:(-freq[s],s)):
    print("B",s,"multiplicity",freq[s],"rank data",ranks[s],"model",model(s))
for M in named+[U]:
    tested=[]
    for S in sorted(C(M,6),key=lambda S:(S[-1]-S[0],S)):
        if S not in ranks: ranks[S]=descent(S)
        tested.append(S)
        if sum(ranks[s][0]<=1 for s in tested)>=3: break
    print("Mask",M,"tested",len(tested),"upper bounds",sorted(Counter(ranks[s][0] for s in tested).items()))
    for s in tested:
        if ranks[s][0]<=1: print("  S",s,"rank data",ranks[s],"model",model(s))
```

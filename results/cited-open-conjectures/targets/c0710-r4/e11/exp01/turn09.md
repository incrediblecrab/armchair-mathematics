```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import and_, or_
from math import isqrt, prod
from hashlib import sha256
import numpy as np
from sympy import factorint

# Final coverage uses the 39 unit certificates only; in particular, neither
# nonunit certificate at 23 is included.
rows = [
 ((0,2,13,18,31,53),{19:148,23:198}), ((0,2,13,18,41,53),{19:79,29:230,31:946}),
 ((0,2,13,27,41,53),{19:120,29:725,31:621}), ((0,2,13,31,41,53),{19:50,23:482}),
 ((0,2,13,18,48,53),{19:282,29:489,31:568}), ((0,1,12,22,51,53),{19:18,23:141}),
 ((0,1,22,35,40,53),{19:265,23:420,29:786}), ((0,2,13,18,31,52),{19:321,23:402}),
 ((0,2,13,31,46,53),{19:174}), ((0,2,27,38,41,53),{23:419,29:98,31:211}),
 ((0,1,12,15,51,53),{23:122,29:62,31:696}), ((0,1,12,17,30,51),{19:204,23:197,31:424}),
 ((0,2,18,27,31,51),{19:228}), ((0,5,22,35,40,53),{19:173,23:66,29:799}),
 ((0,2,27,31,48,53),{19:339}), ((0,1,12,37,40,52),{19:351,23:305,29:582,31:410})]
assert sum(len(ps) for S,ps in rows)==39
def bits(c): return sum(1<<int(i) for i in c)
def arr(c,k): return np.array([bits(t) for t in combinations(c,k)],dtype=np.uint64)
def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def pc(x):
    x=x-((x>>1)&np.uint64(0x5555555555555555))
    x=(x&np.uint64(0x3333333333333333))+((x>>2)&np.uint64(0x3333333333333333))
    return (((x+(x>>4))&np.uint64(0x0f0f0f0f0f0f0f0f))*np.uint64(0x0101010101010101))>>56
def placements(S):
    return {tuple(s+d*t for t in T) for d in range(1,56//S[-1]+1)
            for s in range(57-d*S[-1]) for T in (S,tuple(S[-1]-t for t in reversed(S)))}
def digest(a): return sha256(a.astype("<u8",copy=False).tobytes()).hexdigest()

B=tuple(i for i in range(57) if isqrt(1+24*i)**2==1+24*i)
U=sorted(set(range(57))-set(B))
M=np.concatenate([(arr(B,k)[:,None]|arr(U,13-k)).ravel() for k in (10,11,12)])
for d in range(1,19):
    M=M[(M&(M>>d)&(M>>(2*d))&(M>>(3*d)))==0]
for k in range(12,4,-1):
    L=((3*k-(2 if k%2 else 1))**2-1)//24
    for d in range(1,56//(k-1)+1):
        for s in range(57-(k-1)*d):
            if s>=d and s+(L-1)*d>56: continue
            M=M[pc(M&np.uint64(bits(range(s,min(57,s+L*d),d))))<k]
old=[(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),(0,3,22,25,51,54),
     (0,1,3,13,53,54),(0,1,23,41,52,54),(0,1,2,12,53,55),(0,1,11,30,41,52)]
for S in old:
    for T in placements(S):
        w=np.uint64(bits(T))
        M=M[(M&w)!=w]
M.sort()
assert digest(M)=="455d66388d200bcc81f549f16c75c5e2bb8bcd3ec69e9db5a54ed915176f6c7a"
full=(1<<len(M))-1
at=[pack((M&np.uint64(1<<i))!=0) for i in range(57)]
fail={}
patterns={}
for p in (11,13,17,19,23,29,31):
    R={z*z%p for z in range(p)}
    g=next(z for z in range(1,p) if z not in R)
    patterns[p]={(c,t):bits(i for i in range(57) if c*(i+t)%p in R)
                 for c in (1,g) for t in range(p)}
    fits=np.zeros(len(M),dtype=bool)
    for w in patterns[p].values(): fits|=(M&np.uint64(((1<<57)-1)^w))==0
    fail[p]=pack(~fits)

coverage=[]
byprime={p:0 for p in fail}
pre=post=0
for k,(S,ps) in enumerate(rows,1):
    per={p:0 for p in ps}
    for T in placements(S):
        contained=reduce(and_,(at[i] for i in T))
        for p in ps:
            assert len({i%p for i in T})==6 and any(bits(T)&~w==0 for w in patterns[p].values())
            per[p]|=contained&fail[p]
    for p,b in per.items():
        byprime[p]|=b
        if (k,p) not in ((5,31),(8,23)): pre|=b
    u=reduce(or_,per.values(),0)
    coverage.append(u)
    print("row",k,"prime counts",[(p,b.bit_count()) for p,b in per.items()],
          "union,new,cumulative",u.bit_count(),(u&~post).bit_count(),(post|u).bit_count())
    post|=u
def unpack(v):
    return np.unpackbits(np.frombuffer(v.to_bytes((len(M)+7)//8,"little"),dtype=np.uint8),
                         bitorder="little")[:len(M)].astype(bool)
assert pre.bit_count()==28904
flags=unpack(post)
print("new two primes add",(post&~pre).bit_count(),"distinct masks")
print("prime totals",[(p,b.bit_count()) for p,b in byprime.items()])
print("total excluded/remaining, LE-uint64 digests:",flags.sum(),(~flags).sum(),
      digest(M[flags]),digest(M[~flags]))
print("five all-good-translate rows:",
      reduce(or_,(coverage[k-1] for k in (6,13,14,15,16))).bit_count())

# Compact, independently regenerable descent certificates. Seek witnesses
# using only branch points and affine Q_p points at integral X or X=a/4.
# An incomplete local image is never used for a dimension upper bound.
def add(basis,z):
    while z:
        j=z.bit_length()-1
        if j not in basis: basis[j]=z; return True
        z^=basis[j]
    return False

def verify_descent(S,show=False):
    L=prod(S[1:])
    E=[-L//i for i in S[1:]]
    primes=sorted({2}|{int(p) for i,j in combinations(E,2) for p in factorint(abs(i-j))})
    G=[-1]+primes
    constraints={}
    stages=[]
    for p in [0]+primes:
        w=1 if p==0 else 3 if p==2 else 2
        target=2 if p==0 else 6 if p==2 else 4
        @lru_cache(None)
        def sc(z):
            assert z
            if p==0: return int(z<0)
            v=0
            while z%p==0: z//=p; v^=1
            if p==2: return v|{1:0,3:6,5:4,7:2}[z%8]
            return v|2*int(pow(z%p,(p-1)//2,p)==p-1)
        local={}
        wit=[]
        def record(ds,lab):
            vec=sum(sc(z)<<(w*j) for j,z in enumerate(ds[:4]))
            if add(local,vec): wit.append((lab,vec))
        for j,e in enumerate(E):
            ds=[e-t for t in E]
            ds[j]=prod(x for x in ds if x)
            record(ds,"T"+str(j))
        def point(a,b):
            ds=[a-e*b for e in E]
            if all(ds) and sc(prod(ds))==0: record(ds,str(a) if b==1 else f"{a}/{b}")
        if p:
            if p==2:
                for a in range(1,32,2): point(a,4)
            for j in range(40):
                if len(local)==target: break
                for e in E:
                    for t in range(1,17 if p==2 else p):
                        if t%p: point(e+p**j*t,1)
                        if len(local)==target: break
                    if len(local)==target: break
        assert len(local)<=target
        if len(local)==target:
            cols=[sc(g)<<(w*i) for i in range(4) for g in G]
            # Enumerate the annihilator of this explicitly spanned local
            # image rather than using a nullspace basis from another run.
            normals={}
            for z in range(1,1<<(4*w)):
                if all((t&z).bit_count()%2==0 for t in local.values()) and add(normals,z):
                    add(constraints,bits(j for j,v in enumerate(cols) if (z&v).bit_count()%2))
        stages.append((p,len(local),target,len(constraints)))
        if show: print("place",p,"independent (witness, packed Kummer image)",wit)
    return 4*len(G),len(constraints),stages

for k,(S,ps) in enumerate(rows,1):
    n,r,stages=verify_descent(S,k==6)
    print("affine-only descent row",k,"columns/constraints",n,r,"rank at most",n-r-4,
          "incomplete local places",[p for p,d,t,h in stages if d<t])
    if k==6: print("showcase stages:",stages)
H=(0,1,2,4,7,12,15,22,26,35,40,51,53)
S=rows[5][0]
perm=[(ct,w) for ct,w in patterns[19].items() if bits(S)&~w==0]
print("showcase H and S, their sextuple-only translates, and exactly the extra indices failing:",
      H,S,[(ct,[i for i in H if not(w>>i&1)]) for ct,w in perm])
```

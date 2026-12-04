```python
from itertools import combinations, combinations_with_replacement, permutations, product, groupby
from functools import lru_cache
from collections import Counter
from math import comb, prod

E = 255
def sub(f,g): return f & g == f
def mask(s): return sum(1 << (int(i)-1) for i in s)
def name(f): return ''.join(str(i+1) for i in range(8) if f >> i & 1)
lines = {mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
rk = [f.bit_count()-3+min((E^f).bit_count(),2 if E^f in lines else 3) for f in range(256)]
fl = sorted((f for f in range(256) if all(rk[f|(1<<i)]>rk[f] for i in range(8) if not f>>i&1)),key=lambda f:(rk[f],f))
V = [f for f in fl if 2<=rk[f]<=4]
L,R,H = ([f for f in V if rk[f]==k] for k in (2,3,4))
aut = []
for u,v,w in permutations(range(1,8),3):
    if u^v==w: continue
    img = (u,v,u^v,w,u^w,v^w,u^v^w,8)
    aut.append(tuple(sum(1<<(img[i]-1) for i in range(8) if f>>i&1) for f in range(256)))

# Independent LLPP reconstruction of the entire Euler objective, not just
# spot checks. For simplicial h_G, 1-[L_{h_G}^{-1}] maps to h_G and chi
# extracts degree four after division by 1-h_E. Mobius inversion gives
# -x_F=sum_{G>=F} mu(F,G)h_G.
mu={}
for f in V:
    ds={}
    for g in fl:
        if sub(f,g):
            ds[g]=1 if f==g else -sum(a for h,a in ds.items() if sub(h,g))
    mu[f]=ds
def binpol(t,k):
    b=1
    for j in range(1,k+1): b=b*(t+1-j)//j
    return b
@lru_cache(None)
def monomials(f):
    gs=[E] if f==E else list(mu[f])
    out=[]
    for abcd in combinations_with_replacement(gs,4):
        a,b,c,d=abcd
        # The simplicial Chow degree is one exactly under the
        # dragon Hall-Rado conditions; otherwise it is zero.
        if rk[a|b|c|d]!=5: continue
        if any(rk[x|y|z]<4 for x,y,z in combinations(abcd,3)): continue
        if any(rk[x|y]<3 for x,y in combinations(abcd,2)): continue
        out.append(tuple((g,len(tuple(it))) for g,it in groupby(abcd)))
    return out
@lru_cache(None)
def canon(ch):
    return min(tuple(g[f] for f in ch) for g in aut)
@lru_cache(None)
def llpp(ch,z):
    # For D=8*alpha-sum z_F*x_F the alpha exponent starts at 8-1.
    expo=Counter({E:7})
    for f,v in zip(ch,z):
        for g,m in mu[f].items(): expo[g]+=v*m
    w={g:[(-1)**j*binpol(t,j) for j in range(5)] for g,t in expo.items()}
    return sum(prod(w[g][j] for g,j in m) for m in monomials(ch[0] if ch else E))
def value(ch,z):
    support=tuple(f for f,k in zip(ch,z) if k)
    return llpp(canon(support),tuple(k for k in z if k))
@lru_cache(None)
def newton(ch,ks):
    c=0
    for js in product(*(range(k+1) for k in ks)):
        c+=(-1)**(sum(ks)-sum(js))*prod(comb(k,j) for k,j in zip(ks,js))*value(ch,js)
    return c
def key(bits):
    a=0
    for b in sorted(bits,key=lambda b:(rk[b>>3],b),reverse=True): a=(a<<11)+b
    return a
flags=[()]
for depth in (1,2,3):
    flags += [ch+(f,) for ch in flags if len(ch)==depth-1 for f in V if not ch or (ch[-1]!=f and sub(ch[-1],f))]

# Total Newton order >4 vanishes by dimension. Terms involving
# incomparable flats vanish: [O(x_F)]-1 is supported on E_F, and the
# boundary divisors at incomparable flats are disjoint. Thus this is a
# determining set even for inputs whose positive support is not a flag.
T=Counter()
coeff=[]
probes=0
for ch in flags:
    for ks in product(range(1,5),repeat=len(ch)):
        if sum(ks)>4: continue
        probes+=1
        c=newton(canon(ch),ks)
        if not c: continue
        coeff.append((ch,ks,c))
        for ii in product(*(range(k,7) for k in ks)):
            T[key([8*f+i for f,i in zip(ch,ii)])]+=c*prod(comb(i-1,k-1) for i,k in zip(ii,ks))

# Compare against the actual threshold coefficients used in the search.
Q=Counter()
def term(s,v):
    if v: Q[key(s)]+=v
def triangle(pre,c,ws,v):
    term((pre,),v*c*(c-1)//2)
    for j,(f,w) in enumerate(ws):
        for i in range(1,7):
            a=8*f+i
            term((pre,a),v*(w*c+w*w*(i-1)+w*(w-1)//2))
            for g,t in ws[:j]:
                for k in range(1,7): term((pre,a,8*g+k),v*w*t)
term((),35)
for t in H:
    for i in range(4,7): term((8*t+i,),-comb(i-1,3))
for r in R:
    s=[t for t in H if sub(r,t)]
    for i in range(3,7):
        a=8*r+i;v=comb(i-1,2)
        term((a,),v*(-7+i*(1-len(s))))
        for t in s:
            for k in range(1,7): term((a,8*t+k),v)
for f in L:
    rr=[r for r in R if sub(f,r)]
    for i in range(2,7):
        a=8*f+i;v=1-i
        triangle(a,-6+i*(1-len(rr)),[(r,1) for r in rr],v)
        for t in H:
            if sub(f,t):
                s=[r for r in rr if sub(r,t)]
                triangle(a,i*(len(s)-1),[(t,1)]+[(r,-1) for r in s],-v)
T={k:v for k,v in T.items() if v}
Q={k:v for k,v in Q.items() if v}
bad=[(k,T.get(k,0),Q.get(k,0)) for k in T.keys()|Q.keys() if T.get(k,0)!=Q.get(k,0)]
print("Determining Newton probes:",probes,"LLPP orbit evaluations:",llpp.cache_info().currsize,
      "nonzero Newton coefficients:",len(coeff),flush=True)
print("LLPP vs searched threshold terms:",len(T),len(Q),"mismatches:",len(bad),"first:",bad[:3],flush=True)
assert not bad and len(Q)==132371

# Check sharpness in the actual marked slice from scratch.
A=mask("124");rs=tuple(map(mask,("123","145","246")))
z=[3*max(0,(f&A).bit_count()-1)+2*(f==E) for f in range(256)]
@lru_cache(None)
def mid(p,b): return tuple(f for f in fl if f!=p and f!=b and sub(p,f) and sub(f,b))
checked=0
for p in fl:
    for b in fl:
        if p==b or not sub(p,b): continue
        new=[1<<i for i in range(8) if (b^p)>>i&1]
        newA=[a for a in new if a&A]
        mass={a:0 for a in new}
        for a in (newA if p&A else newA[1:]): mass[a]+=3
        if b==E: mass[new[0]]+=2
        assert sum(mass.values())==z[b]-z[p]
        assert all(sum(v for a,v in mass.items() if a&f)>=z[f]-z[p] for f in mid(p,b))
        checked+=1
# At a flag, place each interval increment at the first new element.
# This kills the flag coefficients by J; only comparable x_F survive by I.
cc={():1}
for j in range(4):
    nxt=Counter()
    for flag,v in cc.items():
        ch=(0,)+flag+(E,)
        for i,(p,b) in enumerate(zip(ch,ch[1:])):
            bit=(b^p)&-(b^p)
            for f in mid(p,b):
                nxt[flag[:i]+(f,)+flag[i:]]+=v*(z[b if f&bit else p]-z[f])
    cc={k:v for k,v in nxt.items() if v}
vol=sum(cc.values())
eul=sum(c*prod(comb(z[f],k) for f,k in zip(ch,ks)) for ch,ks,c in coeff)
print("Sharp class: marked",tuple(z[r] for r in rs),"anchor lines",tuple(z[A&r] for r in rs),
      "h",max(z[f] for f in H),"intervals certified",checked,"Chow V",vol,"LLPP Q",eul)
assert (checked,vol,eul)==(1326,424,0)
```

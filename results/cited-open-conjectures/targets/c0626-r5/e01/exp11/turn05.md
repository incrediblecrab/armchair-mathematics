```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from time import monotonic

start = monotonic()
F = list(product(range(3), repeat=2))
U = [(1,0),(0,1),(1,1),(1,2)]
Z = [tuple(s*x%3 for x in z) for z in U for s in (1,-1)]
words = [tuple((a*x+b*y)%3 for x,y in U) for a,b in F]

@lru_cache(maxsize=131072)
def mul(a,b):
    if a.bit_count()>b.bit_count(): a,b=b,a
    out=0
    while a:
        t=a&-a
        out |= b << (t.bit_length()-1)
        a-=t
    return out

types=sorted((a+b,a,b) for a in range(25) for b in range(a+1) if a+b<=24)
loc={(a,b):tuple(sum(1<<l for l in {p+n for p in range(a+1) for n in range(b+1)
                  if (p-n)%3==r}) for r in range(3)) for _,a,b in types}
bad=[]
def shapes(lo,left,C,A):
    if len(C)==8:
        if not left: bad.append(C)
        return
    for j in range(lo,len(types)):
        n,a,b=types[j]
        if n*(8-len(C))>left: break
        if len(C)==7 and n!=left: continue
        B=mul(A,loc[a,b][0])
        if not (B>>12)&1: shapes(j,left-n,C+((a,b),),B)
shapes(0,24,(),1)
assert len(bad)==376

@lru_cache(None)
def pairings(C):
    if not C: return ((),)
    return tuple(sorted({tuple(sorted(((C[0],C[i]),)+tail))
           for i in range(1,len(C)) if i==1 or C[i]!=C[i-1]
           for tail in pairings(C[1:i]+C[i+1:])}))
@lru_cache(None)
def options(pair):
    (a,b),(c,d)=pair
    f,g=loc[a,b],loc[c,d]
    dic={}
    for s,t in product((1,-1),repeat=2):
        v=tuple(mul(f[(s*r)%3],g[(t*r)%3]) for r in range(3))
        dic.setdefault(v,[]).append((s,t))
    return dic
@lru_cache(maxsize=65536)
def half(f,g,i):
    return tuple(mul(f[w[i]],g[w[i+1]]) for w in words)

# Keep the signed entries of every live word, not just its length support.
# Reordering live nonzero words and simultaneously permuting coordinates
# preserves ALL tagged polynomials. For equal +/- multiplicities we may
# interchange the two sides provided that we also negate the word entries.
def descriptor(scheme,ss,live):
    orders=permutations(live) if len(live)<=4 else [live]
    best=None
    for order in orders:
        rows=[]
        for i,((a,b),s) in enumerate(zip(sum(scheme,()),sum(ss,()))):
            rs=tuple(s*words[j][i//2]%3 for j in order)
            actual=s*(1 if i%2==0 else -1)
            neg=tuple(-r%3 for r in rs)
            if a==b and neg<rs: rs,actual=neg,-actual
            rows.append(((a,b,rs),(i,actual)))
        rows.sort()
        key=tuple(k for k,_ in rows)
        if best is None or key<best[0]: best=key,tuple(v for _,v in rows)
    return best

gaps={}
near={}
nscan=ngap=0
for C in bad:
    best=None
    for scheme in pairings(C):
        O=[options(p) for p in scheme]
        halves=[]
        for i in (0,2):
            D={}
            for f,g in product(O[i],O[i+1]):
                D.setdefault(half(f,g,i),[]).append((f,g))
            halves.append(D)
        for L,R in product(*halves):
            ws=tuple(mul(a,b) for a,b in zip(L,R))
            nscan+=1
            live=tuple(i for i in range(1,9) if ws[i])
            if any(v&(1<<12) for v in ws):
                # Additional adversarial search: retain one sparse projected
                # profile per shape with at most two nonzero live words.
                if len(live)<=2:
                    score=(sum(((v>>10)&63).bit_count() for v in ws),len(live))
                    if best is None or score<best[0]:
                        f=halves[0][L][0]+halves[1][R][0]
                        ss=tuple(O[i][v][0] for i,v in enumerate(f))
                        best=(score,scheme,ss,live)
                continue
            ngap+=1
            # Undo both stages of projected-mask deduplication: tags can
            # distinguish orientations that have identical length masks.
            for ll,rr in product(halves[0][L],halves[1][R]):
                for ss in product(*(O[i][v] for i,v in enumerate(ll+rr))):
                    key,layout=descriptor(scheme,ss,live)
                    gaps[key]=layout
    if best:
        key,layout=descriptor(*best[1:])
        near[key]=(best[0],layout)
print("projected scans, gap scans, inequivalent retained gap descriptors, near descriptors:",
      nscan,ngap,len(gaps),len(near),flush=True)
print("gap descriptors by number of live nonzero words:",
      Counter(len(key[0][2]) for key in gaps),flush=True)

# Exact indexed polynomials by carry-free Kronecker packing. A digit has
# 26 bits, more than any coefficient of a polynomial on 24 indices.
# Twenty-five length digits per tag; actual products never exceed degree 24.
D=26; width=25*D; MOD=(1<<(3*width))-1
def pmul(p,q): return (p*q)%MOD
@lru_cache(None)
def multisets(n):
    return tuple(combinations_with_replacement(range(3),n))
@lru_cache(None)
def tagpoly(T):
    A=Counter({(0,0):1})
    for t in T:
        A+=Counter({(j+1,(h+t)%3):v for (j,h),v in A.items()})
    return A
@lru_cache(None)
def localpolys(a,b,rs):
    out={}
    for T in multisets(a):
        if T!=min(tuple(sorted((t+h)%3 for t in T)) for h in range(3)): continue
        for B in multisets(b):
            P=[0]*3
            for (p,h),v in tagpoly(T).items():
                for (n,j),z in tagpoly(B).items():
                    P[(p-n)%3]+=(v*z)<<(D*(p+n)+width*((h+j)%3))
            val=tuple(P[r] for r in (0,)+rs)
            out.setdefault(val,(T,B))
    return tuple(out.items())

ALL=(1<<25)-1
digitHi=sum(1<<(D*i+D-1) for i in range(25))
digitLo=sum(((1<<(D-1))-1)<<(D*i) for i in range(25))
chunk=(1<<width)-1
@lru_cache(maxsize=65536)
def compact(p):
    S=0
    for i in range(3):
        q=p&chunk; p>>=width
        z=(((q+digitLo)&digitHi)>>(D-1))
        # D=26 is 1 modulo 25: reduction packs the separated bits.
        S|=((z%ALL or (ALL if z else 0))<<(25*i))
    return S
def rot(S,d):
    if not d: return S
    j=25*d
    return ((S<<j)&((1<<75)-1))|(S>>(75-j))

extras=list(combinations_with_replacement(range(3),5))
Qs=[tagpoly(b) for b in extras]
EA=(1<<len(Qs))-1
cover=[[sum(1<<j for j,Q in enumerate(Qs)
            if any((M>>(5-l))&1 and (t+h)%3==0 for l,t in Q))
        for M in range(64)] for h in range(3)]
@lru_cache(maxsize=65536)
def check(S):
    A=[(S>>(25*h))&ALL for h in range(3)]
    passed=0
    for h,v in enumerate(A): passed |= cover[h][(v>>10)&63]
    pad=any((v>>12)&1 for v in A) or any(
        (mul(mul(A[i],A[j]),A[(-i-j)%3])>>36)&1
        for i in range(3) for j in range(i,3))
    return EA^passed,pad

def test(key,layout,deadline):
    slots=sorted(range(8),key=lambda i:len(localpolys(*key[i])))
    choices=[localpolys(*key[i]) for i in slots]
    ar=len(key[0][2])
    # Offsets removed in making T canonical generate precisely this additive
    # subspace of shifts of live words. Keep a lift for any failed test.
    shifts={(0,)*ar:()}
    for a,b,rs in key:
        shifts={tuple((v+j*r)%3 for v,r in zip(d,rs)):vs+(j,)
                for d,vs in shifts.items() for j in range(3)}
    cases=0
    seen=set()
    selected=[None]*8
    failed=None
    def rec(i,ps):
        nonlocal cases,failed
        if i==8:
            cp=tuple(map(compact,ps))
            if cp in seen: return
            seen.add(cp)
            for d,offs in shifts.items():
                S=cp[0]
                for h,v in zip(d,cp[1:]): S |= rot(v,h)
                missing,pad=check(S)
                cases+=1
                if missing or not pad:
                    templates=[None]*8
                    for ((j,s),(T,B),off) in zip(layout,selected,offs):
                        templates[j]=(s,tuple((t+off)%3 for t in T),
                                          tuple((t-off)%3 for t in B))
                    qi=(missing&-missing).bit_length()-1
                    N=None
                    if missing:
                        N=sum(v*sum((p>>(D*(15-l)+width*((-h-dh)%3)))% (1<<D)
                              for p,dh in zip(ps,(0,)+d))
                              for (l,h),v in Qs[qi].items())
                        assert N==0
                    failed=(templates,extras[qi] if missing else None,N,pad,S)
                    return
            return
        if i<7 and monotonic()>deadline: raise TimeoutError
        for v,tags in choices[i]:
            selected[slots[i]]=tags
            rec(i+1,tuple(pmul(a,b) for a,b in zip(ps,v)))
            if failed: return
    rec(0,(1,)*(1+ar))
    return cases,failed

for title,items,deadline in [
    ("ALL projected gaps",list(sorted(gaps.items())),start+263),
    ("sparse near misses",[(k,v[1]) for k,v in sorted(near.items(),key=lambda kv:(kv[1][0],kv[0]))],start+267)]:
    done=cases=0
    failure=None
    try:
        for key,layout in items:
            n,failure=test(key,layout,deadline)
            cases+=n; done+=1
            if failure: break
    except TimeoutError:
        pass
    print(title,"descriptors completed",done,"/",len(items),
          "normalized support profiles x live-word shifts",cases,
          "first failure (signed templates at Z, extras, exact N15, pad36, support)",failure,
          "Z",Z,"elapsed",round(monotonic()-start,1),flush=True)
    if failure: break
```

```python
from math import comb
from functools import cache
from collections import Counter

N = 9
zero = (0,)*N
def pad(h): return tuple(h)+(0,)*(N-len(h))
@cache
def ci(t):
    h = (1,)
    for d in t:
        h = tuple(sum(h[i-j] for j in range(d) if 0<=i-j<len(h))
                  for i in range(len(h)+d-1))
    return h
@cache
def mac(v,i):
    a=0
    for j in range(i,0,-1):
        if not v: break
        k=j
        while comb(k+1,j)<=v: k+=1
        v-=comb(k,j); a+=comb(k+1,j+1)
    return a
def le(a,b): return all(x<=y for x,y in zip(a,b))
def growth(h):
    return h==zero or (h[0]==1 and all(
        h[i+1]<=mac(h[i],i)-int(i>=2 and h[i]>0) for i in range(1,N-1)))
@cache
def link(h,t):
    H=ci(t)
    return pad(tuple(H[i]-h[len(H)-1-i] for i in range(len(H))))
@cache
def fits(h,t):
    return min(h)>=0 and le(h,pad(ci(t))) and growth(h) and growth(link(h,t))
def gen(t,p=(1,),length=None):
    H=ci(t)
    if length is not None and not sum(p)<=length<=sum(p)+sum(H[len(p):]): return
    if len(p)==len(H):
        h=pad(p)
        if fits(h,t): yield h
        return
    i=len(p)-1; cap=H[i+1]
    if i: cap=min(cap,mac(p[i],i)-int(i>=2 and p[i]>0))
    for j in range(cap+1): yield from gen(t,p+(j,),length)
def peel(h,s,k=1):
    if not le(s,h) or s[:k]!=h[:k]: return None
    return pad(tuple(x-y for x,y in zip(h[k:],s[k:])))
T=(3,3,3); K=(2,3,3,3); U=(2,3,3); L=(3,3); H=(3,3,3,3)

# Independent audit: use only exact sequences in the two orders, plus
# CI containment/linkage in the actual embedding dimension of each quotient.
# No Gorenstein-quotient enumeration or dual common-section identity.
@cache
def basic(h,t):
    todo=[(h,t)]; seen=set()
    while todo:
        v,s=todo.pop()
        if (v,s) in seen: continue
        seen.add((v,s))
        if not fits(v,s): return False
        if v==zero: continue
        todo.append((link(v,s),s))
        e=v[1]
        # The ideal of the quadrics in e variables has height >= e-dimmax
        # by linear Noether normalization. Also >e independent quadrics
        # cannot have a common factor, since multiples of one linear
        # factor have dimension e. Extend each such sequence by cubics.
        dimmax=max(q for q in range(e+1) if comb(q+1,2)<=v[2])
        nq=comb(e+1,2)-v[2]
        nreg=max(e-dimmax,int(nq>0),2*int(nq>e))
        for j in range(nreg+1):
            todo.append((v,(2,)*j+(3,)*(e-j)))
    return True

binary={h for h in gen(L) if basic(h,L)}|{zero}
tern={h for h in gen(T) if basic(h,T)}|{zero}
conic={h for h in gen(U) if basic(h,U)}|{zero}
@cache
def decomp(h,kind,n):
    S={"binary":binary,"tern":tern,"conic":conic}[kind]
    if n==1: return h in S
    return any(decomp(v,kind,n-1) for s in S if (v:=peel(h,s)) is not None)

@cache
def checkq(h,mode):
    if not basic(h,K): return False
    if mode=="any": return True
    if mode=="split":
        return all(decomp(v,"tern",2) for v in (h,link(h,K)))
    todo=[(h,K)]; seen=set()
    while todo:
        v,t=todo.pop()
        if (v,t) in seen: continue
        seen.add((v,t))
        if not basic(v,t): return False
        if v==zero: continue
        todo.append((link(v,t),t))
        if v[1]<=3:
            if v not in conic: return False
            continue
        if v[2]<=8: todo.append((v,(2,2,3,3)))
        if v[2]<=6 and not decomp(v,"conic",2): return False
        if v[3]<=9 and not decomp(v,"conic",3): return False
    return True

As=[a for a in gen(H,(1,4,10),35) if sum(a[:5])<=30 and sum(a[6:])<=1]
print("A profiles before/after embedding-dimension linkage:",len(As),
      sum(basic(a,H) for a in As))
print("sizes binary/ternary/ternary on a quadric:",len(binary),len(tern),len(conic))
for mode in ("any","split","irreducible"):
    counts=Counter(); survivors=[]
    for a in As:
        if not basic(a,H): continue
        for b in tern:
            c=peel(a,b)
            if c is None or not le(c,a) or not checkq(c,mode): continue
            counts["forward triples"]+=1
            for g in tern:
                if not le(g,b): continue
                e=tuple(a[i]-(g[i-2] if i>=2 else 0) for i in range(N))
                if min(e)<0 or not le(c,e) or not checkq(e,mode): continue
                counts["two orders"]+=1
                for d in tern:
                    if not le(d,b) or not le(d,e): continue
                    if d!=b or mode=="irreducible":
                        if d not in conic or not decomp(d,"binary",2): continue
                    j,k=peel(b,d,2),peel(e,d)
                    if j not in tern or k is None or not le(j,g) or not le(k,c): continue
                    if not checkq(k,mode): continue
                    survivors.append((a,b,c,g,e,d)); break
    print(mode,dict(counts),"common-section witnesses",len(survivors),
          "distinct triples",len({row[:3] for row in survivors}))
    for row in survivors[:4]: print(" a,b,c,g,e,d:",row)
```

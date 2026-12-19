```python
from math import comb
from functools import cache
from collections import Counter

N = 9
O = (0,)*N
def pad(h): return tuple(h)+(0,)*(N-len(h))
def ci(ds):
    h = [1]
    for d in ds:
        h = [sum(h[i-j] for j in range(d) if 0 <= i-j < len(h))
             for i in range(len(h)+d-1)]
    return tuple(h)
@cache
def mac(x,i):
    v = 0
    for j in range(i,0,-1):
        if not x: break
        k = j
        while comb(k+1,j) <= x: k += 1
        x -= comb(k,j)
        v += comb(k+1,j+1)
    return v
def growth(h):
    return h == O or (h[0] == 1 and all(
        h[i+1] <= mac(h[i],i) - (i >= 2 and h[i] > 0)
        for i in range(1,N-1)))
def link(h,ds):
    H = ci(ds)
    return pad([u-v for u,v in zip(H,reversed(h[:len(H)]))])
@cache
def fits(h,ds):
    H = pad(ci(ds))
    return (all(0 <= v <= u for v,u in zip(h,H)) and growth(h)
            and growth(link(h,ds)))
def vectors(ds,prefix=(1,),length=None):
    H = ci(ds)
    def rec(p):
        if length is not None and not sum(p) <= length <= sum(p)+sum(H[len(p):]):
            return
        if len(p)==len(H):
            h = pad(p)
            if fits(h,ds): yield h
            return
        i = len(p)-1
        cap = H[i+1]
        if i: cap = min(cap,mac(p[i],i)-(i>=2 and p[i]>0))
        for x in range(cap+1): yield from rec(p+(x,))
    yield from rec(prefix)
def peel(h,s,k=1):
    """Solve h=s+t^k v with nonnegative v, choosing the zero-padded v."""
    d = tuple(u-v for u,v in zip(h,s))
    if any(d[:k]) or min(d)<0: return None
    return pad(d[k:])
def le(h,g): return all(x<=y for x,y in zip(h,g))

types = [(3,), (3,3), (3,3,3), (2,3,3)]
families = {t:set(vectors(t))|{O} for t in types}

def decomposable(h, pieces, n):
    if n==1: return h in pieces
    return any(v is not None and decomposable(v,pieces,n-1)
               for s in pieces if (v:=peel(h,s)) is not None)

# Necessary tests in three variables: any pencil of ternary quadrics
# contains a product of two lines; the locus of three-line cubics in
# P^9 has dimension 6. Every linear slice contains a binary cubic CI.
T,U = (3,3,3),(2,3,3)
binary = families[(3,3)]
while True:
    old = {t:S.copy() for t,S in families.items()}
    for t in (T,U):
        for h in old[t]-{O}:
            for v in (h,link(h,t)):
                if v==O: continue
                if ((v[1]<=2 and v not in binary) or
                    (v[2]<6 and v[1]==3 and v not in old[U]) or
                    (v[2]<=4 and not decomposable(v,binary,2)) or
                    (v[3]<=6 and not decomposable(v,binary,3))):
                    families[t].discard(h)
                    break
    if all(families[t]==old[t] for t in types): break
tern, conic = families[T], families[U]
@cache
def decomp(h,which,n):
    return decomposable(h,tern if which=="tern" else conic,n)

H4,K4,K22 = (3,3,3,3),(2,3,3,3),(2,2,3,3)
As = [a for a in vectors(H4,(1,4,10),35) if sum(a[:5])<=30 and sum(a[6:])<=1]
raw = []
for a in As:
    for b in vectors(T,(1,3,6)):
        c = peel(a,b)
        if c is not None and fits(c,K4) and le(c,a):
            raw.append((a,b,c))

@cache
def cone(h):
    # An irreducible Q restricts nontrivially to EVERY plane. A split
    # cubic in the colon ideal therefore decomposes h into THREE shifted
    # ternary quotients each containing (Q|plane, cubic, cubic).
    # If there are >=4 quadrics, rank <=2 occurs by codimension three.
    # A second quadric is automatically coprime to this irreducible Q.
    todo = [(h,K4)]
    seen = set()
    while todo:
        v,t = todo.pop()
        if (v,t) in seen: continue
        seen.add((v,t))
        if not fits(v,t): return False
        if v==O: continue
        todo.append((link(v,t),t))
        if v[1]<4:
            if v not in conic: return False
            continue
        if v[2]<=8: todo.append((v,K22))
        if v[2]<=6 and not decomp(v,"conic",2): return False
        if v[3]<=9 and not decomp(v,"conic",3): return False
    return True

def splitq(h):
    return fits(h,K4) and all(decomp(v,"tern",2) for v in (h,link(h,K4)))

def solve(mode):
    goodq = splitq if mode=="split" else cone
    after = Counter()
    live = []
    for a,b,c in raw:
        if b not in tern or not goodq(c): continue
        after["forward"]+=1
        # In (ell Q,F1,F2,F3) the residual also contains ell Q.
        # If a split cubic is forced just by a_3<=9, test it as well.
        if any((mode=="split" or v[3]<=9) and not decomp(v,"tern",3)
               for v in (a,link(a,H4))): continue
        after["split cubic"]+=1
        alternatives = []
        # Reverse the order: E=A/QA, G=A/(0:Q), a=e+t^2 g.
        for g in tern:
            if not le(g,b): continue
            e = tuple(a[i]-(g[i-2] if i>=2 else 0) for i in range(N))
            if min(e)<0 or not le(c,e) or not goodq(e): continue
            # D=A/(ell,Q); binary factors of Q|ell come from the common
            # vertex. Q|ell can be zero in the split case.
            for d in tern:
                if not le(d,b) or not le(d,e): continue
                if mode=="cone" and (d not in conic or not decomposable(d,binary,2)):
                    continue
                if mode=="split" and d!=b and (d not in conic or not decomposable(d,binary,2)):
                    continue
                j,k = peel(b,d,2),peel(e,d)
                if (j is None or k is None or j not in tern or
                    not le(j,g) or not le(k,c) or not goodq(k)): continue
                alternatives.append((g,e,d))
        if not alternatives: continue
        after["reverse and common section"]+=1
        live.append((a,b,c,alternatives))
    print(mode,dict(after))
    print("by (a3,b3,c2)",sorted(Counter((a[3],b[3],c[2])
          for a,b,c,_ in live).items()))
    for a,b,c,alts in live[:8]:
        print(" a,b,c =",a,b,c," reverse g,e,d =",alts[0])
    return live

print("initial A and triples:",len(As),len(raw))
print("ternary ordinary/conic and binary family sizes, including zero:",
      len(tern),len(conic),len(binary))
split_live = solve("split")
cone_live = solve("cone")
omega = sorted((p for p in __import__("itertools").product(range(4),repeat=5)
                if sum(p)==3 and 3 not in p[1:4]),reverse=True)[5]
print("omega'_6, H'_6:",omega,sum(omega[i]*3**(3-i) for i in range(4)))
```

```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache

# Test whether one construction covers arbitrarily many pentagons.
# Contract each pentagon. The quotient is 5-regular and 5-edge-connected:
# every nontrivial quotient cut has pentagons on both shores. Tutte gives
# a perfect matching X (each odd component of Q-S sends >=5 edges to S).
# Removing X leaves a 4-regular multigraph, hence two oriented 2-factors
# A,B. The five ports of each pentagon are X,A-in,A-out,B-in,B-out.
# Allow unrestricted colors on the X joins. Can the other joins be
# handled by fixed colors and complementary caps, for ALL local orders?
def canon(p):
    p = tuple(p)
    return min(a[i:]+a[:i] for a in (p,p[::-1]) for i in range(5))

orders = sorted({canon(p) for p in permutations(range(5))})
assert len(orders) == 12 and all(o[0] == 0 for o in orders)
pairs = list(combinations(range(12),2)) + [(i,i) for i in range(12)]
FULL = 15
def bit(c):
    return 0 if c < 2 else 1 << (c-2)
def subs(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y-1)&x

# For edge i of the rim use endpoints i and i+1 mod 5. X is at vertex 0.
# Check ordinary rim colors by incidence and strong rim colors by the
# fact that all five rim edges are pairwise at line distance <=2.
rims = [r for r in product(range(6),repeat=5)
        if all(r[i]!=r[i-1] for i in range(5))
        and all(r.count(c)<=1 for c in range(2,6))]
def port_ok(r,i,c):
    if c < 2:
        return c not in (r[i-1],r[i])
    return all(r[(i+j)%5]!=c for j in (-2,-1,0,1))

@lru_cache(None)
def fragments(o,a,b):
    # Return one witness per local boundary signature. The four mask
    # entries are the strong RIM colors at the four non-X terminals.
    rec = {}
    for c in range(6):
        port = (c,a,a,b,b)
        stub = tuple(port[k] for k in o)
        if any(stub[i]>=2 and stub[i]==stub[i-1] for i in range(5)):
            continue
        for r in rims:
            if all(port_ok(r,i,t) for i,t in enumerate(stub)):
                masks = tuple(bit(r[(o.index(k)-1)%5]) | bit(r[o.index(k)])
                              for k in range(5))
                rec.setdefault((masks[1:],16*c+masks[0]),r)
    return rec

@lru_cache(None)
def friends(s):
    # Signature is (X color, mask of other strong colors at X).
    c, mask = divmod(s,16)
    return sum(1<<(16*c+h) for h in range(16) if not h&mask)

@lru_cache(None)
def allowed_partner(S):
    U=0
    while S:
        lo=S&-S
        U |= friends(lo.bit_length()-1)
        S ^= lo
    return U

def table(a,b):
    aa,bb=FULL^bit(a),FULL^bit(b)
    rows=[]
    for o in orders:
        row=Counter()
        for (m,s) in fragments(o,a,b):
            ai,ao,bi,bo=m
            if ai&ao or bi&bo:
                continue
            assert not (ai|ao)&~aa and not (bi|bo)&~bb
            for z in subs(aa&~(ai|ao)):
                for w in subs(bb&~(bi|bo)):
                    row[ai|z,bi|w] |= 1<<s
        rows.append(row)
    return rows

best=None
best_local=None
universal=[]
for a,b in ((0,0),(0,1),(0,2),(2,2),(2,3)):
    rows=table(a,b)
    hist=Counter()
    for I,J in product(subs(FULL^bit(a)),subs(FULL^bit(b))):
        S=[r[I,J] for r in rows]
        bad=tuple((i,j) for i,j in pairs if not allowed_partner(S[i])&S[j])
        hist[len(bad)]+=1
        key=(len(bad),-sum(x.bit_count() for x in S),a,b,I,J)
        if best is None or key<best:
            best=key
            best_local=(bad,S)
        if not bad:
            universal.append((a,b,I,J))
    print("A,B join colors",a,b,"schemes by number of incompatible order pairs",
          dict(sorted(hist.items())),flush=True)

_,_,a,b,I,J=best
bad,S=best_local
print("universal schemes",len(universal),"best (A,B,A-in mask,B-in mask)",(a,b,I,J),
      "bad pairs",bad,"orders",orders,"X signature counts",[s.bit_count() for s in S],flush=True)

def witness(o,state):
    caps=(I,FULL^bit(a)^I,J,FULL^bit(b)^J)
    return next(r for (m,s),r in fragments(o,a,b).items()
                if s==state and all(not x&~y for x,y in zip(m,caps)))

def verify(E,C):
    assert len(C)==len(E)==len(set(E))
    for c in range(6):
        F={e for e,x in zip(E,C) if x==c}
        U={v for e in F for v in e}
        assert len(U)==2*len(F)
        if c>=2:
            assert {e for e in E if e[0] in U and e[1] in U}==F

def edge(u,v):
    return min(u,v),max(u,v)

# Independently verify certificates on a pair with eight pendant edges:
# not merely the pentagon-local conditions used to generate signatures.
certs=[]
for i,j in pairs:
    if (i,j) in bad:
        continue
    s,t=next((s,t) for s in range(96) if S[i]>>s&1
             for t in range(96) if S[j]>>t&1 and friends(s)>>t&1)
    ri,rj=witness(orders[i],s),witness(orders[j],t)
    E=[edge(k+v,k+(v+1)%5) for k in (0,5) for v in range(5)]+[(0,5)]
    C=list(ri+rj)+[s//16]
    for k,o in ((0,orders[i]),(5,orders[j])):
        for v in range(1,5):
            E.append((k+v,10+4*(k//5)+v-1))
            C.append(a if o[v] in (1,2) else b)
    verify(E,C)
    certs.append((i,j,''.join(map(str,ri)),''.join(map(str,rj)),s//16))
print("independently verified capped pair witnesses",len(certs),"of",len(pairs),
      "first",certs[0] if certs else None,flush=True)
if universal:
    print("ALL pair witnesses (order indices, left rim, right rim, X color)",certs,flush=True)
```

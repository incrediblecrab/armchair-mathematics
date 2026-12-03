```python
from itertools import combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache
from math import factorial, prod, comb

def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z-=b

def tr(H,b):
    return tuple(sum(1<<r for r,z in enumerate(H) if z>>j&1) for j in range(b))

# Independent profile audit. A component of the heavy forest has at most
# eight vertices and at most four in either part, including isolated vertices.
profiles=[]
for p in range(5,16):
    for q in range(p,16-p):
        r=15-p-q
        for h in range(15+r):
            c=15+r-h
            if 15+r>8*c or q+r>4*c or p+r>4*c: continue
            for ell in range(max(0,4-r),h-q-5*r+1):
                profiles.append((p,q,r,ell,h))
print("profiles from component and degree inequalities",profiles)

# Generate components independently as sorted nonzero row masks, not from
# a tree library. Also count their labelings via their automorphism orders.
def relabel(x,perm):
    return sum(1<<perm[j] for j in bits(x))
def types():
    out={(1,0,(0,)):1,(0,1,()):1}
    for a in range(1,5):
        for b in range(1,5):
            for H in combinations_with_replacement(range(1,1<<b),a):
                C=tr(H,b)
                if 0 in C or sum(z.bit_count() for z in H)!=a+b-1: continue
                leaves=sum(z.bit_count()==1 for z in H+C)
                if a+b+leaves>10: continue
                rows=1
                while True:
                    cols=0
                    for i in bits(rows): cols|=H[i]
                    new=sum(1<<i for i,z in enumerate(H) if z&cols)
                    if new==rows: break
                    rows=new
                if rows.bit_count()!=a: continue
                images=[tuple(sorted(relabel(z,p) for z in H)) for p in permutations(range(b))]
                if min(images)==H:
                    out[a,b,H]=images.count(H)*prod(factorial(v) for v in Counter(H).values())
    return out

Ts=types()
def forests(h):
    for F in combinations_with_replacement(sorted(Ts),15-h):
        if (sum(t[0] for t in F),sum(t[1] for t in F))!=(8,7): continue
        off=0; H=[]
        for a,b,t in F:
            H.extend(z<<off for z in t); off+=b
        aut=prod(Ts[t] for t in F)*prod(factorial(v) for v in Counter(F).values())
        num,rem=divmod(factorial(8)*factorial(7),aut)
        assert not rem
        yield tuple(H),num

@lru_cache(None)
def signatures(i,j,dx,dy,ell):
    out=[]
    for x in range(min(dx+1,7)+1):
        y=12-i-j-x
        if not 0<=y<=min(dy+2,8): continue
        a=max(0,j-2); b=max(0,i-3)
        if x*a+y*b<=ell and (x==0 or a<=ell-3) and (y==0 or b<=ell-3):
            out.append((i,j,x,y))
    return out

def domains(H,ell):
    C=tr(H,7)
    D={(r,c):set() for r,h in enumerate(H) for c in bits(h)}
    mins=[0]+[min(C[c].bit_count() for c in bits(J)) for J in range(1,128)]
    for I in range(1,256):
        once=twice=0
        for r in bits(I):
            twice|=once&H[r]; once|=H[r]
        ii=I.bit_count(); dy=min(H[r].bit_count() for r in bits(I))
        for J in range(1,128):
            z=once&J
            if z.bit_count()!=1 or twice&z: continue
            c=z.bit_length()-1; r=(I&C[c]).bit_length()-1
            D[r,c].update(signatures(ii,J.bit_count(),mins[J],dy,ell))
    return D

def pack(D):
    if not all(D.values()): return "local"
    stars=[]
    for side in (0,1):
        for v in {e[side] for e in D}:
            es=[e for e in D if e[side]==v]
            stars.append((es,(1,3,7,2+len(es)) if side==0 else (0,2,8,1+len(es))))
    while True:
        changed=False
        for es,(ia,ib,hi,lo) in stars:
            pairs=[{(s[ia],s[ib]) for s in D[e]} for e in es]
            for k,e in enumerate(es):
                other={(0,0)}
                for t,p in enumerate(pairs):
                    if k!=t:
                        other={(a+i,b+j) for a,b in other for i,j in p if a+i<=hi and b+j<=lo}
                keep={(i,j) for i,j in pairs[k] if any(a+i<=hi and b+j<=lo for a,b in other)}
                if not keep: return "star"
                new={s for s in D[e] if (s[ia],s[ib]) in keep}
                if len(new)!=len(D[e]): D[e]=new; changed=True
        if not changed: return "survives"

survivors=[]
for _,_,_,ell,h in profiles:
    orbit=Counter(); labeled=Counter()
    for H,mult in forests(h):
        result=pack(domains(H,ell))
        orbit[result]+=1; labeled[result]+=mult
        if result=="survives": survivors.append((ell,h,H))
    print("ell,h",ell,h,"orbits",dict(orbit),"labeled heavy forests",dict(labeled),flush=True)
print("remaining",survivors)
assert survivors==[(4,12,(1,1,2,2,14,16,16,112))]

# Independent max-flow implementation for the last forest. Only inspect
# two siblings (4,2) and (4,3); report their forced head-side signatures.
import networkx as nx
H=survivors[0][2]; C=tr(H,7)
def split(d,m):
    return tuple(tuple(sorted(v for i,v in enumerate(d) if (m>>i&1)==s)) for s in (1,0))
@lru_cache(None)
def flow(ra,rb,ca,cb):
    G=nx.DiGraph()
    for i,d in enumerate(ra+rb):
        G.add_edge("s",i,capacity=d)
        for j in range(len(ca)+len(cb)):
            if i>=len(ra) or j>=len(ca):
                G.add_edge(i,16+j,capacity=1)
    for j,d in enumerate(ca+cb): G.add_edge(16+j,"t",capacity=d)
    assert sum(ra+rb)==sum(ca+cb)
    return nx.maximum_flow_value(G,"s","t")==sum(ra+rb)
def lowmask(m,u):
    return (1<<m)-1 | (((1<<u)-1)<<4)

def leaf_pair(sp):
    ar=(4,)*4+(5,)*3; ac=tuple(6+(j==sp)-z.bit_count() for j,z in enumerate(C))
    br=tuple(6-z.bit_count() for z in H); bc=(4,)*4+(5,)*4
    ys={2:set(),3:set()}
    for c in ys:
        for I in range(1,256):
            if I&C[c]!=1<<4: continue
            other=0
            for i in bits(I^(1<<4)): other|=H[i]
            for J in range(1,128):
                if J&H[4]!=1<<c or J&other: continue
                n=12-I.bit_count()-J.bit_count()
                for xm in range(5):
                    for xu in range(4):
                        y=n-xm-xu
                        if y<0 or y>8-xm: continue
                        if not flow(*split(ar,lowmask(xm,xu)),*split(ac,J)): continue
                        for ym in range(max(0,y-4),min(y,4-xm)+1):
                            yu=y-ym
                            if flow(*split(br,I),*split(bc,lowmask(ym,yu))):
                                ys[c].add((J,ym,yu))
    disjoint=[(a,b) for a in ys[2] for b in ys[3]
              if not a[0]&b[0] and a[1]+b[1]<=4 and a[2]+b[2]<=4
              and sum(a[1:])+sum(b[1:])<=5]
    print("degree-7 col",sp,"leaf head signatures (high mask,matched low,unmatched low)",
          sorted(ys[2]),sorted(ys[3]),"compatible pairs",len(disjoint),flush=True)
for sp in range(7): leaf_pair(sp)
print("distinct exact flows",flow.cache_info().currsize)
```

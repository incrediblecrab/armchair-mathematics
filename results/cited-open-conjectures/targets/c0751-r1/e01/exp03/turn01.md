```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import gcd
import sympy as sp

S14 = [(-5,-5),(5,-5),(-1,-2),(1,-2),(-2,-1),(-1,-1),(2,-1),
       (-2,1),(-1,1),(2,1),(-1,2),(1,2),(-5,5),(5,5)]
S16 = S14 + [(-3,-3),(3,3)]
S18 = S16 + [(-3,3),(3,-3)]
A1 = ([(3*i-1,-1) for i in range(-1,3)] +
      [(2*i-1,0) for i in range(-5,7) if i != 1] +
      [(3*i+1,1) for i in range(-2,2)] + [(-1,2)])
bases = dict(S14=S14,S16=S16,S18=S18,A1=A1)

def m(P,u):
    a,b,c = u
    return len({a*x+b*y+c*z for x,y,z in P})

print("uniform S14: (k,m(0,1,1))",
      [(k,m([(x,y,z) for x,y in S14 for z in range(1-2*k,2*k,2)],(0,1,1)))
       for k in (1,2,3,4,5,8,32)])

def endpoint_equations(P):
    # For a direction represented by exactly two footprint pairs, the
    # maximal lifted slope and the minimal lifted slope must each tie.
    # Adding/subtracting the ties gives equations on midpoints/widths.
    blocks = defaultdict(list)
    for i,j in combinations(range(len(P)),2):
        a,b = (P[j][h]-P[i][h] for h in (0,1))
        if (a,b)<(0,0):
            i,j,a,b = j,i,-a,-b
        g = gcd(a,b)
        blocks[a//g,b//g].append((i,j,g))
    M,W = [],[]
    for block in blocks.values():
        if len(block)!=2: continue
        (i,j,g),(k,l,h) = block
        mid,w = [0]*len(P),[0]*len(P)
        for t,v in ((i,-h),(j,h),(k,g),(l,-g)): mid[t]+=v
        for t,v in ((i,h),(j,h),(k,-g),(l,-g)): w[t]+=v
        M.append(mid); W.append(w)
    N = sp.Matrix(W).nullspace() if W else list(sp.eye(len(P)).columnspace())
    print("twice-determined",len(W),"mid-rank",sp.Matrix(M).rank(),
          "width-nullity",len(N),"forced singleton sites",
          [P[i] for i in range(len(P)) if all(v[i]==0 for v in N)])

def choices(name,x,y):
    if name=="shift":
        return (range(0,8),range(1,9))
    if name=="clip":
        return (range(0,8),range(0,5))
    if name=="split":
        return ((0,1,2,6,7,8),(0,1,5,6,7,8))
    if name=="halve":
        return (range(0,8),range((x+y)%2,8,2))
    if name=="spoke":
        r=max(abs(x),abs(y))
        return (range(-r,2),range(-1,r+2))
    raise ValueError(name)

def literal_masks(n):
    count=1<<n
    pos=[]
    for i in range(n):
        h=1<<i
        mask=((1<<h)-1)<<h
        size=2*h
        while size<count:
            mask |= mask<<size
            size*=2
        pos.append(mask)
    return (1<<count)-1,pos

normals = [(0,0,1),(0,1,1),(1,0,1),(1,1,1),(1,-1,1)]
normals += sorted((u for u in product(range(-4,5),range(-4,5),range(1,6))
                   if gcd(*u)==1 and u not in normals),
                  key=lambda u:(sum(map(abs,u)),u))

def search(P,name,full,pos):
    tracks = [(set(a),set(b)) for a,b in (choices(name,x,y) for x,y in P)]
    neg = [full^v for v in pos]
    oddsize=0
    for i,(A,B) in enumerate(tracks):
        if len(A)%2: oddsize ^= neg[i]
        if len(B)%2: oddsize ^= pos[i]
    live=full^oddsize
    milestones=[live.bit_count()]
    last=None
    for j,u in enumerate(normals,1):
        a,b,c=u
        levels=defaultdict(list)
        for i,((x,y),(A,B)) in enumerate(zip(P,tracks)):
            off=a*x+b*y
            for z in A|B:
                levels[off+c*z].append((i,(z in A)+2*(z in B)))
        odd=0
        for terms in levels.values():
            if any(flag==3 for i,flag in terms):
                occupied=full
            else:
                occupied=0
                for i,flag in terms:
                    occupied |= neg[i] if flag==1 else pos[i]
            odd ^= occupied
        before=live
        live &= ~odd
        if j<=5: milestones.append(live.bit_count())
        if not live:
            idx=(before & -before).bit_length()-1
            points=[(x,y,z) for i,(x,y) in enumerate(P)
                    for z in tracks[i][(idx>>i)&1]]
            last=(idx,u,m(points,u))
            assert last[-1]%2
            break
    print(name,"assignments",1<<len(P),"after size, then first normals",milestones,
          "normals tested",j,"survive",live.bit_count(),
          "last witness (mask,u,m)",last,flush=True)

for label,P in bases.items():
    print("\n",label,"sites",len(P),flush=True)
    endpoint_equations(P)
    full,pos=literal_masks(len(P))
    for name in ("shift","clip","split","halve","spoke"):
        search(P,name,full,pos)
```


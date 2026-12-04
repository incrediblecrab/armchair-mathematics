```python
from bisect import bisect_right
from itertools import product
from math import gcd
from time import monotonic

# Canonical basis (a,b),(0,c) for the lattice of the unassigned columns.
# c=0 denotes rank one.
def insert(H, u, v):
    if H is None:
        return u, v, 0
    a, b, c = H
    d = gcd(a, u)
    newc = gcd(c, abs((a*v-b*u)//d))
    if a == d:
        newb = b
    else:
        y = pow(u//d, -1, a//d)
        newb = ((d-y*u)//a)*b + y*v
    return d, newb % newc if newc else newb, newc

def residue(H, s, v):
    a, b, c = H
    q, r = divmod(s, a)
    z = v-q*b
    return r, z % c if c else z

# Continuous relaxation of two signed moments, with the first held fixed.
# The maximum second moment fills the largest slopes first.
def feasible(P, Q, X, lo, k, s, v):
    mass = P[k+1]-P[lo]
    if abs(s) > mass:
        return False
    vol = Q[k+1]-Q[lo]
    for z, y in ((s,v),(-s,-v)):
        budget = mass+z
        i = bisect_right(P, P[lo]+budget//2, lo, k+1)-1
        used = P[i]-P[lo]
        if y > 2*(Q[i]-Q[lo])+(budget-2*used)*X[i]-vol:
            return False
    return True

def control():
    W = [2,3,7,9,13]
    X = [81,49,25,9,1]
    P,Q = [0],[0]
    for w,x in zip(W,X):
        P.append(P[-1]+w)
        Q.append(Q[-1]+w*x)
    for lo in range(len(W)):
        H = None
        for k in range(lo,len(W)):
            H = insert(H,W[k],W[k]*X[k])
            for ds in product((-1,0,1), repeat=k-lo+1):
                s = sum(d*W[lo+i] for i,d in enumerate(ds))
                v = sum(d*W[lo+i]*X[lo+i] for i,d in enumerate(ds))
                assert residue(H,s,v)==(0,0) and feasible(P,Q,X,lo,k,s,v)
control()

def run(n, stop=3299):
    L = n-6521+1
    j = 1-n%2
    P,Q,W,V,X = [0],[0],[],[],[]
    B = 1
    for k in range(stop):
        x = n-2*k
        w = B*x**j
        W.append(w); V.append(w*x*x); X.append(x*x)
        P.append(P[-1]+w); Q.append(Q[-1]+V[-1])
        B = B*(n-k)//(k+1)

    # These are minus the possible complete signed prefix contributions.
    # Include both overall signs since the last nonzero term is made positive.
    alt = (sum(W[:L:2])-sum(W[1:L:2]), sum(V[:L:2])-sum(V[1:L:2]))
    targets = {(0,0),alt,(-alt[0],-alt[1])}
    if n%2==0:
        targets.update(((P[L],Q[L]),(-P[L],-Q[L])))

    hs, permitted = {}, {}
    H = None
    for k in range(L,stop):
        H = insert(H,W[k],V[k])
        hs[k] = H
        permitted[k] = {residue(H,s,v) for s,v in targets}

    roots = []
    for t in range(stop):
        if t and feasible(P,Q,X,0,t-1,W[t],V[t]):
            roots.append(t)
    print(n, "dominance exclusions",stop-len(roots),"remaining",len(roots),
          "range",(min(roots),max(roots)) if roots else None,flush=True)

    def visit(t,budget,deadline):
        # s,v are the signed contributions already chosen above k.
        stack=[(t-1,W[t],V[t])]
        nodes=lat=geom=deep=0
        while stack and nodes<budget:
            k,s,v=stack.pop()
            nodes+=1
            if nodes%1024==0 and monotonic()>deadline:
                return False,nodes,lat,geom,deep,None
            deep=max(deep,t-k)
            if k<L:
                if (s,v) in targets:
                    return False,nodes,lat,geom,deep,("exact folded survivor",t)
                continue
            if not feasible(P,Q,X,0,k,s,v):
                geom+=1
                continue
            if residue(hs[k],s,v) not in permitted[k]:
                lat+=1
                continue
            stack.extend(((k-1,s-W[k],v-V[k]),(k-1,s,v),(k-1,s+W[k],v+V[k])))
        return not stack,nodes,lat,geom,deep,None

    todo=roots
    done=[]
    start=monotonic()
    for cap in (1500,25000,250000):
        pending=[]; nodes=lat=geom=deep=0
        survivors=[]
        for i,t in enumerate(todo):
            if monotonic()-start>80:
                pending.extend(todo[i:])
                break
            ok,nn,nl,ng,dd,hit=visit(t,cap,start+80)
            nodes+=nn;lat+=nl;geom+=ng;deep=max(deep,dd)
            if hit is not None: survivors.append(hit)
            if ok: done.append(t)
            else: pending.append(t)
        print(n,"node cap",cap,"nodes",nodes,"lattice prunes",lat,
              "geometric prunes",geom,"max depth",deep,
              "exhausted cumulatively",len(done),"pending",pending,
              "folded hits",survivors,flush=True)
        todo=pending
        if not todo or survivors or monotonic()-start>80:
            break

for n in (8247,8252,8253):
    run(n)
```

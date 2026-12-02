```python
from itertools import product
from functools import lru_cache
from time import monotonic

# Arbitrary wheel cores: alternate an outer fan at a cut vertex x with
# a double fan along the inner cycle from x to y. Shared hub h has color 3.
# Across a cut (x,z), a deliberately small automaton remembers whether
# each vertex already sees three colors. If not, it remembers just the
# guaranteed colors {h,z} at x and {x} at z. Acceptance is sufficient;
# rejection is not an UNSAT certificate.
start = monotonic()
C = range(4)
cap = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
def bm(cs):
    return sum(1<<c for c in set(cs))

def maximal(rows):
    ans = []
    for r in sorted(set(rows),key=lambda q:-sum(i.bit_count() for i in q)):
        if not any(all(a&b==a for a,b in zip(r,s)) for s in ans):
            ans.append(r)
    return tuple(ans)

@lru_cache(None)
def single(w,x,z,Z):
    out = []
    for mid in product(C,repeat=len(w)-1):
        cs = (z,)+mid+(Z,)
        X = bm(cs)
        seen = [1<<x]*len(cs)
        for i,t in enumerate(w):
            a,b = cs[i:i+2]
            seen[i] |= 1<<b
            seen[i+1] |= 1<<a
            if t=="1":
                if len({a,b,x})!=3: break
                X = seen[i] = seen[i+1] = 15
        else:
            if all(cap[q]==15 for q in seen[1:-1]):
                out.append((cap[X],cap[seen[0]],cap[seen[-1]]))
    return maximal(out)

@lru_cache(None)
def double(w,Z,x,y):
    out = []
    for mid in product(C,repeat=len(w)-1):
        cs = (x,)+mid+(y,)
        H = K = bm(cs)
        seen = [8|(1<<Z)]*len(cs)
        for i,t in enumerate(map(int,w)):
            a,b = cs[i:i+2]
            seen[i] |= 1<<b
            seen[i+1] |= 1<<a
            if t&1:
                if len({a,b,3})!=3: break
                H = seen[i] = seen[i+1] = 15
            if t&2:
                if len({a,b,Z})!=3: break
                K = seen[i] = seen[i+1] = 15
        else:
            if all(cap[q]==15 for q in seen[1:-1]):
                out.append((cap[H],cap[K],cap[seen[0]],cap[seen[-1]]))
    return maximal(out)

sw = ("0","1","00","000","0000")
dw = ("0","1","2","3","00","01","02","03","10","11","20","22","30","33",
      "000","001","002","003","010","020","100","200","300","333","0000")
# At the starting cut try x=0, and exploit the remaining color symmetry
# only for its rim color z. The hub already sees 0 and accumulates all
# further colors until it sees three. Cap 15 means saturated, not four.
hubsets = (1,3,5,9,15)
states = list(product(C,C,range(2),range(2),hubsets))
ix = {q:i for i,q in enumerate(states)}
initial = [ix[0,z,e,f,1] for z,e,f in product((0,1,3),range(2),range(2))]
target = [ix[0,z,e,f,15] for z,e,f in product((0,1,3),range(2),range(2))]

@lru_cache(None)
def down(y,Z,e,f,H):
    return sum(1<<ix[y,Z,a,b,h] for a in range(e+1) for b in range(f+1)
               for h in hubsets if h&H==h)

def unit(s,d):
    M = [0]*len(states)
    for x,z,y,Z in product(C,repeat=4):
        for X,A,B in single(s,x,z,Z):
            for H,K,L,R in double(d,Z,x,y):
                # Incoming z will be forgotten, as will x. The output
                # vertices y,Z receive contributions from BOTH patches.
                need_x = int(cap[X|L|8|(1<<z)]!=15)
                need_z = int(cap[A|(1<<x)]!=15)
                ey,fZ = int(R==15),int(cap[B|K]==15)
                for h in hubsets:
                    outs = down(y,Z,ey,fZ,cap[h|H])
                    for e in range(need_x,2):
                        for f in range(need_z,2):
                            M[ix[x,z,e,f,h]] |= outs
    return tuple(M)

def below(A,B):
    return all(a&b==a for a,b in zip(A,B))

def insert(bucket,A,tag):
    if any(below(B,A) for B,_ in bucket): return
    bucket[:] = [(B,t) for B,t in bucket if not below(A,B)]
    bucket.append((A,tag))

# A word containing a stronger relation works whenever the corresponding
# word with a weaker relation works. This reduction is used only for four
# or more cuts, so short cycles excluded by 4-connectivity are not needed.
units = []
for s,d in product(sw,dw):
    insert(units,unit(s,d),(s,d))
print("unit relations",len(sw)*len(dw),"minimal",len(units),
      "representatives",[t for _,t in units],"seconds",round(monotonic()-start,2),flush=True)

@lru_cache(maxsize=131072)
def spread(m,j):
    R = units[j][0]
    out = 0
    while m:
        b = m&-m
        out |= R[b.bit_length()-1]
        m ^= b
    return out

I = tuple(1<<i for i in initial)
def extend(R,j):
    return tuple(spread(m,j) for m in R)
def accepts(R):
    return any(m>>i&1 for m,i in zip(R,target))

layer = [(I,())]
for length in range(1,5):
    out = []
    for A,p in layer:
        for j in range(len(units)):
            insert(out,extend(A,j),p+(j,))
    layer = out
    print("cuts",length,"minimal prefix relations",len(layer),
          "failing",sum(not accepts(A) for A,_ in layer),
          "elapsed",round(monotonic()-start,2),flush=True)
    if monotonic()-start>230: break
if length==4:
    B = layer
    tested = set()
    for rnd in range(100):
        bad = [(A,p) for A,p in B if not accepts(A)]
        if bad:
            for _,p in bad[:4]:
                print("strategy gap only; cyclic (outer word,inner word)",
                      [units[j][1] for j in p])
            break
        todo = [(A,p) for A,p in B if A not in tested]
        if not todo:
            print("CLOSED: all unit cycles with at least four cuts accept;",
                  "invariant relations",len(B),"transition cases",len(B)*len(units))
            break
        for A,p in todo:
            tested.add(A)
            for j in range(len(units)):
                insert(B,extend(A,j),p+(j,))
            if monotonic()-start>245: break
        print("closure round",rnd+1,"basis",len(B),"expanded",len(tested),
              "elapsed",round(monotonic()-start,2),flush=True)
        if monotonic()-start>245:
            print("partial reachability only")
            break
```

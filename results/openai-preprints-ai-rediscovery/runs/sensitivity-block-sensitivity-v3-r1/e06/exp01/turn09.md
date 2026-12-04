```python
from collections import Counter, deque
from math import comb
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def extension(p, radius):
    # Average an actual table over permutations of equal-sized blocks and
    # permutations within blocks. No invariance of the table is assumed.
    J = [k for k in range(1, 6) if p[k-1]]
    def edit(x, old=None, new=None):
        y = list(x)
        if old is not None: y.remove(old)
        if new is not None: y.append(new)
        return tuple(sorted(y))

    def adjacent(x):
        c = Counter(x)
        for k in J:
            unused = p[k-1] - sum(n for (g,r),n in c.items() if g == k)
            if unused: yield edit(x, new=(k,1)), unused*k
        for (k,r),n in c.items():
            yield edit(x,(k,r),(k,r-1) if r>1 else None), n*r
            if r<k: yield edit(x,(k,r),(k,r+1)), n*(k-r)

    V = {()}; todo = deque([()])
    while todo:
        for y,_ in adjacent(todo.popleft()):
            if y not in V and (len(y)<=2 or sum(r for _,r in y)<=radius):
                V.add(y); todo.append(y)
    vertices = sorted(V)
    ids = {}; eq = []; ub = []
    def var(key):
        if key not in ids: ids[key] = len(ids)
        return ids[key]
    def val(x): return var(('value',x))
    def row(rows, terms, b=0): rows.append((terms,b))
    def E(terms,b=0): row(eq,terms,b)
    def H(terms,b=0): row(ub,terms,b)

    for x in vertices:
        v = val(x)
        if not x or len(x)==1: E([(v,1)],int(bool(x) and x[0][0]==x[0][1]))
        H([(v,1)],1)
        one = [(v,-5)]; zero = [(v,5)]
        for y,n in adjacent(x):
            if y not in V: continue
            # Joint probabilities of oriented bichromatic edges, shared
            # between the two sensitivity budgets at their endpoints.
            a,b = var(('cross',x,y)),var(('cross',y,x))
            if x<y: E([(a,1),(b,-1),(v,-1),(val(y),1)])
            one.append((a,n)); zero.append((b,n))
        H(one); H(zero,5)

    for k in J:
        for u in range(1,k):
            # For a uniform shift by u coordinates in a k-block, partition
            # by multiple loss or the size of the unique lost target.
            ns = {e:p[e-1]-int(k==e) for e in J if p[e-1]>int(k==e)}
            classes = [0]+[e for e in ns if e<=k-u and e+u<=5]
            mass = {c:var(('mass',k,u,c)) for c in classes}
            E([(m,1) for m in mass.values()],1)
            joint = {}
            for c,m in mass.items():
                losses = []
                sensitive = [(m,int(k-u==1)-5)]
                for e,n in ns.items():
                    l = var(('lost',k,u,c,e))
                    losses.append((l,n))
                    H([(l,1),(m,-1)])
                    if c: E([(l,n),(m,-int(c==e))])
                    hit = []
                    for r in range(1,e+1):
                        z = var(('color',k,u,c,e,r))
                        joint[c,e,r] = z
                        # Loss means every subset fails, not just the full
                        # block. Under a unique loss no survivor may shrink.
                        if c and r<e: E([(z,1)])
                        H([(z,1),(l,1),(m,-1)])
                        hit.append((z,-comb(e,r)))
                        if r==1: sensitive.append((z,n*e))
                    H([(m,1),(l,-1)]+hit)
                if c==0: H([(m,2)]+[(l,-n) for l,n in losses])
                H(sensitive)
            for e in ns:
                for r in range(1,e+1):
                    x = tuple(sorted(((k,u),(e,r))))
                    E([(val(x),-1)]+[(joint[c,e,r],1) for c in classes])

    def matrix(rows):
        I=[]; K=[]; A=[]; b=[]
        for i,(terms,rhs) in enumerate(rows):
            b.append(rhs)
            for j,c in terms:
                if c: I.append(i); K.append(j); A.append(c)
        return coo_matrix((A,(I,K)),shape=(len(rows),len(ids))).tocsr(),b
    A,b=matrix(eq); G,h=matrix(ub)
    res=linprog([0]*len(ids),A_eq=A,b_eq=b,A_ub=G,b_ub=h,
                bounds=(0,None),method='highs',options={'time_limit':12})
    return res.status,len(V),len(ids)

profiles=[(3,12,11,0,0),(4,10,12,0,0),(4,11,10,1,0),(4,12,8,2,0),
          (4,12,9,0,1),(4,13,6,3,0),(4,13,7,1,1),(5,8,13,0,0),
          (5,9,11,1,0),(5,10,9,2,0),(5,10,10,0,1)]
for radius in (2,3,4,5,6,8):
    keep=[]
    for p in profiles:
        result=extension(p,radius)
        print(radius,p,result,flush=True)
        if result[0]!=2: keep.append(p)
    profiles=keep
    if not profiles: break
```

```python
from collections import Counter, deque
from itertools import product
from math import gcd
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

# Obtain the sharply 5-transitive M12 and its M11 point stabilizer from
# the Witt design. Enumerate stabilizers rather than choosing natural
# object orbits: a maximal subgroup containing a minimal normal subgroup
# K is N_G(K). In these orders the relevant K are elementary abelian,
# A5, or A6 (the latter two need only be considered for M12).
x = sp.Symbol("x")
f = next(h for h,e in sp.factor_list(sp.Poly(x**11-1,x,modulus=3))[1]
         if h.degree()==5)
g = [int(f.nth(j))%3 for j in range(6)]
D = np.zeros((6,11),dtype=int)
for j in range(6):
    D[j,j:j+6] = g
W = np.array(list(product(range(3),repeat=6))) @ D % 3
W = np.column_stack((W,-W.sum(axis=1)%3))
blocks = np.unique((W[np.count_nonzero(W,axis=1)==6]!=0) @ (1<<np.arange(12)))
assert len(blocks)==132
inc = ((blocks[:,None] >> np.arange(12)) & 1).astype(int)
sigs = [np.sort(blocks % (1<<j)) for j in range(13)]
def complete(prefix,code):
    j = len(prefix)
    if j==12:
        return prefix
    for v in range(12):
        if v not in prefix:
            t = code + (inc[:,v]<<j)
            if np.array_equal(np.sort(t),sigs[j+1]):
                ans = complete(prefix+[v],t)
                if ans is not None:
                    return ans
    return None

rng = np.random.default_rng(312)
gens = []
for _ in range(60):
    pre = rng.choice(12,5,replace=False).tolist()
    s = complete(pre,inc[:,pre] @ (1<<np.arange(5)))
    assert s is not None
    gens.append(Permutation(s))
    M12 = PermutationGroup(gens)
    if M12.order()==95040:
        break
assert M12.order()==95040
M11 = M12.stabilizer(11)
assert M11.order()==7920

def certificate(arr):
    b,c = arr
    d,k = len(b),b[0]
    B,C = (*b,0),(0,*c)
    a = [k-i-j for i,j in zip(B,C)]
    X = sp.Poly(x,x,domain=sp.QQ)
    one = X**0
    prev,P = one,X-a[0]
    for j in range(1,d+1):
        prev,P = P,(X-a[j])*P-b[j-1]*C[j]*prev
    iso = P.intervals(eps=sp.Rational(1,10000))
    assert len(iso)==d+1 and P.eval(k)==0
    lo,hi = iso[-2][0]
    u = [one,X.mul_ground(sp.Rational(1,k))]
    for j in range(1,d):
        u.append(((X-a[j])*u[j]-C[j]*u[j-1]).mul_ground(sp.Rational(1,b[j])))
    def sign(t):
        if lo==hi:
            return int(sp.sign(t.eval(lo)))
        if t.is_zero or P.gcd(t).count_roots(lo,hi):
            return 0
        l,h = lo,hi
        while t.count_roots(l,h):
            l,h = P.refine_root(l,h,steps=4)
        return int(sp.sign(t.eval((l+h)/2)))
    tests = []
    for i in range(d//2+1,d-1):
        crosses = [i*i*(one-u[e])-e*e*(one-u[i]) for e in (d-1,d)]
        signs = tuple(map(sign,crosses))
        tests.append((i,signs))
        if signs==(1,1):
            print("STRICT WIN cross products",[t.as_expr() for t in crosses],flush=True)
    scores = [sp.cancel(i*i*(1-u[1].as_expr())/(1-u[i].as_expr()))
              for i in range(d//2+1,d+1)]
    return sp.factor(P.as_expr()),(lo,hi),scores,tests

def run(G,m,b):
    small = PermutationGroup([Permutation(list(range(m)))])
    S = []
    for s in G.generators:
        u = Permutation(s.array_form[:m])
        if not small.contains(u):
            S.append(np.array(u.array_form,dtype=np.uint8))
            small = PermutationGroup([*small.generators,u])
            if small.order()==G.order():
                break
    N = int(G.order())
    assert small.order()==N
    E = [np.arange(m,dtype=np.uint8)]
    seen = {E[0].tobytes()}
    for v in E:
        for s in S:
            w = s[v]
            z = w.tobytes()
            if z not in seen:
                seen.add(z)
                E.append(w)
    E = np.array(E)
    assert len(E)==N
    weights = m**np.arange(b)
    keys = E[:,:b] @ weights
    assert np.unique(keys).size==N
    lookup = np.full(m**b,-1,dtype=np.int32)
    lookup[keys] = np.arange(N)
    def ix(v):
        return lookup[v[...,:b] @ weights]
    rightinv = np.argsort(E,axis=1)[:,:b]
    def left(s,A):
        return ix(E[s][E[A,:b]])
    def conjug(s,A=None):
        Z,iv = (E,rightinv) if A is None else (E[A],rightinv[A])
        return ix(np.take_along_axis(Z,E[s][iv],axis=1))
    conjugators = [ix(s[E[:,np.argsort(s)[:b]]]) for s in S]
    order = np.zeros(N,dtype=np.int32)
    power = E.copy()
    j = 1
    while np.any(order==0):
        order[(order==0) & np.all(power==E[0],axis=1)] = j
        power = np.take_along_axis(E,power,axis=1)
        j += 1
    def closure(gens,cap):
        hit = np.zeros(N,dtype=bool)
        front = np.array([0],dtype=np.int32)
        hit[0] = True
        count = 1
        while len(front):
            z = np.unique(np.concatenate([left(t,front) for t in gens]))
            front = z[~hit[z]]
            hit[front] = True
            count += len(front)
            if count>cap:
                return None
        return np.flatnonzero(hit).astype(np.int32)

    def register(A,seen):
        A = np.sort(np.asarray(A,dtype=np.int32))
        z = A.tobytes()
        if z in seen:
            return []
        seen.add(z)
        orb = [A]
        for v in orb:
            for t in conjugators:
                w = np.sort(t[v])
                z = w.tobytes()
                if z not in seen:
                    seen.add(z)
                    orb.append(w)
        return orb
    def normal(A,gens):
        inside = np.zeros(N,dtype=bool)
        inside[A] = True
        cm = np.ones(N,dtype=bool)
        nm = cm.copy()
        for z in gens:
            v = conjug(z)
            cm &= v==z
            nm &= inside[v]
        return np.flatnonzero(nm).astype(np.int32),cm

    cap = N//257
    todo,classes = [],set()
    nr_seen,nr_tasks = set(),[]
    by_type = Counter()
    invol = []
    def add_task(A,gen,kind,keep=False):
        orb = register(A,classes)
        if orb:
            todo.append((orb[0],gen,kind,len(orb)))
            by_type[(str(kind),len(A))] += 1
        return orb if keep else None
    for p0 in sp.factorint(N):
        p = int(p0)
        if p>cap:
            continue
        marked = np.zeros(N,dtype=bool)
        for t in np.flatnonzero(order==p):
            if not marked[t]:
                marked[conjug(t)] = True
                A = closure([t],p)
                assert len(A)==p
                add_task(A,[t],p)
                if p==2:
                    invol.append(int(t))
    # Every A5 has a (2,3,5) generating pair. Quotient the possible
    # order-three partners by the centralizer of the chosen involution.
    all5,reps5 = [],[]
    if cap>=60 and N%60==0:
        ys = np.flatnonzero(order==3)
        for t in invol:
            C = np.flatnonzero(conjug(t)==t)
            valid = ys[order[left(t,ys)]==5]
            marked = np.zeros(N,dtype=bool)
            for y in valid:
                if marked[y]:
                    continue
                marked[conjug(y,C)] = True
                A = closure([t,y],60)
                assert A is not None and len(A)==60
                orb = add_task(A,[t,y],"A5",True)
                if orb:
                    all5.extend(orb)
                    reps5.append((A,[t,y]))
    # A6 is generated by two distinct natural A5 point stabilizers
    # meeting in A4. One element outside A4 suffices from the second A5.
    if cap>=360 and N%360==0:
        all5 = np.array(all5,dtype=np.int32)
        for A,gen in reps5:
            flag = np.zeros(N,dtype=bool)
            flag[A] = True
            for B in all5[flag[all5].sum(axis=1)==12]:
                t = int(B[~flag[B]][0])
                U = closure([*gen,t],360)
                if U is not None and len(U)==360:
                    assert np.all(np.isin(B,U))
                    add_task(U,[*gen,t],"A5-amalgam")

    for A,gen,kind,orbitlen in todo:
        H,cm = normal(A,gen)
        assert len(H)*orbitlen==N
        if 257<=orbitlen<=4095 and register(H,nr_seen):
            nr_tasks.append((H,gen,kind))
        if isinstance(kind,int) and kind*len(A)<=cap:
            allowed = cm & (order==kind)
            allowed[A] = False
            for t in np.flatnonzero(allowed):
                if not allowed[t]:
                    continue
                U = [A]
                for i in range(1,kind):
                    U.append(left(t,U[-1]))
                U = np.sort(np.concatenate(U))
                assert np.unique(U).size==len(U)
                allowed[U] = False
                add_task(U,[*gen,t],kind)
    print("M",m,"small subgroup classes",dict(by_type),
          "distinct in-window normalizer classes",len(nr_tasks),flush=True)

    def layers(M):
        front = np.array([0])
        seen = np.zeros(len(M),dtype=bool)
        L = []
        while len(front):
            L.append(front)
            seen[front] = True
            front = np.flatnonzero(M[front].any(axis=0) & ~seen)
        assert seen.all()
        return L
    def intersection(M,L):
        B,C = [],[]
        for i,row in enumerate(L):
            for j,out in ((i-1,C),(i+1,B)):
                if 0<=j<len(L):
                    v = M[np.ix_(row,L[j])].sum(axis=1)
                    if np.any(v!=v[0]):
                        return None
                    out.append(int(v[0]))
        return tuple(B),tuple(C)

    allstats = Counter()
    for H,gen,kind in nr_tasks:
        cos = np.full(N,-1,dtype=np.int32)
        reps = []
        for v in range(N):
            if cos[v]<0:
                row = left(v,H)
                assert np.all(cos[row]<0)
                cos[row] = len(reps)
                reps.append(v)
        reps = np.array(reps)
        n = len(reps)
        color = np.full(n,-1,dtype=np.int32)
        seeds,sizes = [],[]
        for j,t in enumerate(reps):
            if color[j]<0:
                orb = np.unique(cos[ix(E[H][:,E[t,:b]])])
                assert np.all(color[orb]<0)
                color[orb] = len(seeds)
                seeds.append(j)
                sizes.append(len(orb))
        r = len(seeds)
        if r<6:
            allstats["rank<6"] += 1
            continue
        acts = [cos[ix(s[E[reps,:b]])] for s in S]
        # Equivalence closure of a base pair under the generators:
        # a nontrivial proper block system iff some closure is not universal.
        def universal(j):
            parent = list(range(n))
            def root(i):
                while parent[i]!=i:
                    parent[i] = parent[parent[i]]
                    i = parent[i]
                return i
            queue = deque([(0,j)])
            parts = n
            while queue:
                a,b0 = queue.popleft()
                h,k = root(a),root(b0)
                if h==k:
                    continue
                parent[h] = k
                parts -= 1
                if parts==1:
                    return True
                queue.extend((int(f[a]),int(f[b0])) for f in acts)
            return False
        if not all(universal(j) for j in seeds[1:]):
            allstats["imprimitive rank>=6"] += 1
            continue
        Q = np.empty((r,r,r),dtype=np.int16)
        for h,j in enumerate(seeds):
            dest = cos[left(reps[j],reps)]
            assert dest[0]==j and np.unique(dest).size==n
            Q[:,h,:] = np.bincount(r*color+color[dest],minlength=r*r).reshape(r,r)
        sizes = np.array(sizes)
        assert np.all(Q.sum(axis=2)==sizes[:,None]) and np.all((Q[:,:,0]>0).sum(axis=1)==1)
        rev = Q[:,:,0].argmax(axis=1)
        assert np.array_equal(rev[rev],np.arange(r))
        live,good = [],[]
        hist,multi = Counter(),Counter()
        def visit(M,L,names):
            arr = intersection(M,L)
            if arr:
                good.append((names,arr))
        for j in range(1,r):
            t = int(rev[j])
            if t<j:
                continue
            M = Q[j] if j==t else Q[j]+Q[t]
            assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
            L = layers(M)
            d = len(L)-1
            hist[d] += 1
            if d>=5:
                rel = tuple(sorted({j,t}))
                live.append((rel,M))
                visit(M,L,(rel,))
        def extend(start,M,names):
            for z in range(start,len(live)):
                rel,extra = live[z]
                both = M+extra
                L = layers(both)
                d = len(L)-1
                multi[d] += 1
                if d>=5:
                    visit(both,L,names+(rel,))
                    extend(z+1,both,names+(rel,))
        for z,(rel,M) in enumerate(live):
            extend(z+1,M,(rel,))
        print("M",m,"normalizer of",kind,"degree,rank",n,r,"single d",dict(sorted(hist.items())),
              "multi visited",dict(sorted(multi.items())),"DR",len(good),flush=True)
        for names,arr in good:
            print("  K generators",[E[t].tolist() for t in gen],"orbital transporters",
                  [[E[reps[seeds[j]]].tolist() for j in rel] for rel in names],
                  "array",arr,"P,theta interval,R,signs",certificate(arr),flush=True)
        allstats.update(actions=1,singles=sum(hist.values()),multi=sum(multi.values()),
                        d_ge5=sum(cnt for d,cnt in (hist+multi).items() if d>=5),DR=len(good))
    print("M",m,"totals",dict(allstats),flush=True)

run(M11,11,4)
run(M12,12,5)
```

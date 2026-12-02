```python
from itertools import permutations, combinations
from math import gcd, lcm, prod
import numpy as np
from sympy import Matrix, eye, zeros, ZZ
from sympy.matrices.normalforms import hermite_normal_form as hnf, smith_normal_form as snf

def compose(p, q):
    return tuple(p[i] for i in q)

def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))

def sign(p):
    return (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])

def order(p):
    remaining = set(range(len(p)))
    ans = 1
    while remaining:
        x = min(remaining)
        k = 0
        while x in remaining:
            remaining.remove(x)
            x = p[x]
            k += 1
        ans = lcm(ans, k)
    return ans

class Group:
    def __init__(self, name, elements):
        self.name = name
        self.g = sorted(elements)
        G = self.g
        self.n = n = len(G)
        self.idx = idx = {p:i for i,p in enumerate(G)}
        self.e = e = idx[tuple(range(len(G[0])))]
        self.mul = [[idx[compose(p,q)] for q in G] for p in G]
        m = np.array(self.mul, dtype=np.int64)
        self.inv = iv = np.array([idx[inverse(p)] for p in G])
        self.conj = m[m, iv[:,None]]  # [g,x] = g x g^-1
        self.cl = self.conj.min(axis=0)
        # Each entry: label, complex degree, Galois orbit size, sum of its characters.
        self.ch = []
        def add(label, d, k, vals):
            self.ch.append((label, d, k, np.array(vals, dtype=np.int64)))
        add("1", 1, 1, [1]*n)
        if name == "S5":
            s = np.array([sign(p) for p in G])
            w = np.array([sum(i == x for i,x in enumerate(p))-1 for p in G])
            w2 = w[m.diagonal()]
            v = (w*w+w2)//2-w-1
            for label,d,a in [("sgn",1,s),("4",4,w),("4s",4,s*w),
                               ("5",5,v),("5s",5,s*v),("6",6,(w*w-w2)//2)]:
                add(label,d,1,a)
        else:
            orders = [order(p) for p in G]
            if name == "A5":
                cols = [1,2,3,5]
                rows = [("3+3'",3,2,[6,-2,0,1]),("4",4,1,[4,0,1,-1]),
                        ("5",5,1,[5,1,-1,0])]
            else:
                cols = [1,2,3,4,7]
                rows = [("3+3'",3,2,[6,-2,0,2,-1]),("6",6,1,[6,2,0,0,-1]),
                        ("7",7,1,[7,-1,1,-1,0]),("8",8,1,[8,0,-1,0,1])]
            for label,d,k,v in rows:
                add(label,d,k,[v[cols.index(o)] for o in orders])
        for i,(_,d,k,a) in enumerate(self.ch):
            assert a[e] == d*k
            for j,(_,_,_,b) in enumerate(self.ch):
                assert int(a@b) == (n*k if i == j else 0)
        assert np.array_equal(sum(d*a for _,d,_,a in self.ch),
                              n*(np.arange(n) == e))

    def subgroup(self, gens):
        todo = [self.e]
        seen = set(todo)
        for t in todo:
            for g in gens:
                x = self.mul[t][g]
                if x not in seen:
                    todo.append(x)
                    seen.add(x)
        return frozenset(seen)

    def subgroups_up_to_conjugacy(self):
        trivial = frozenset([self.e])
        queue = [(trivial, ())]
        seen = {trivial}
        for H, gens in queue:
            covered = set(H)
            for x in range(self.n):
                if x in covered:
                    continue
                covered.update(self.mul[h][x] for h in H)
                K = self.subgroup(gens+(x,))
                if K not in seen:
                    seen.update(frozenset(map(int,row)) for row in self.conj[:,sorted(K)])
                    queue.append((K, gens+(x,)))
        return sorted(queue, key=lambda a: (len(a[0]), a[1]))

def fixed_dims(G,H):
    out = []
    for _,_,k,a in G.ch:
        s = int(a[sorted(H)].sum())
        assert s % (k*len(H)) == 0
        out.append(s//(k*len(H)))
    return out

def action_rows(R, P):
    # Every entry of (sum_j u_j R_j)P=P gives one augmented row.
    t = len(R)
    left = (R@P).reshape(t,-1).T
    rows = set()
    for row in np.column_stack((left,P.ravel())):
        a = tuple(map(int,row))
        d = gcd(*a)
        if d:
            if next(x for x in a if x) < 0:
                d = -d
            rows.add(tuple(x//d for x in a))
    A = Matrix(sorted(rows))
    return A.extract(A.T.rref()[1], range(t+1))

def kernel_columns(A):
    # HNF uses unimodular column operations. The columns zero below the
    # identity block give the whole integer kernel, not just a finite-index span.
    m = A.cols
    D = hnf(eye(m).col_join(A))
    free = [j for j in range(m) if D[m:,j].is_zero_matrix]
    return D.extract(range(m),free)

def smith_factors(A):
    D = snf(hnf(A), domain=ZZ)
    return tuple(abs(int(D[i,i])) for i in range(min(D.shape)) if D[i,i])

def lift_solution(A,b):
    m = A.cols
    D = hnf(eye(m).col_join(A))
    ix = [j for j in range(m) if not D[m:,j].is_zero_matrix]
    a = D.extract(range(m,D.rows),ix).gauss_jordan_solve(b)[0]
    assert all(x.is_Integer for x in a)
    return D.extract(range(m),ix)*a

def search(G,H,gens):
    n = G.n
    dims = fixed_dims(G,H)
    assert max(dims) == 1 and G.subgroup(gens) == H
    orbits = sorted({tuple(sorted(set(map(int,row))))
                     for row in G.conj[sorted(H),:].T})
    reps = np.array([o[0] for o in orbits])
    t = len(orbits)
    orb = np.empty(n,dtype=int)
    for j,o in enumerate(orbits):
        orb[list(o)] = j
    src = orb[G.conj[G.inv][:,reps]]
    R = np.empty((t,t,t),dtype=np.int64)
    for j,o in enumerate(orbits):
        for i in range(t):
            R[j,i] = np.bincount(src[list(o),i],minlength=t)
    unit = n*np.eye(t,dtype=np.int64)
    projectors = [np.tensordot(d*a[reps],R,axes=1) for _,d,_,a in G.ch]
    assert np.array_equal(sum(projectors),unit)
    for P in projectors:
        assert np.array_equal(P@P,n*P)
    active = [i for i in range(1,len(G.ch)) if projectors[i].any()]
    assert all(dims[i] == 1 for i in active)
    actions = {i:action_rows(R,projectors[i]) for i in active}
    classes = [np.where(G.cl[reps] == c)[0].tolist() for c in sorted(set(G.cl))]
    label = lambda i: G.ch[i][0]
    print(G.name, "|H|",len(H),"generator images",[G.g[x] for x in gens],
          "orbits",t,"fixed isotypic ranks",
          [(label(i),int(projectors[i].trace())//n) for i in active],flush=True)

    for size in range(1,len(active)+1):
        for S in combinations(active,size):
            F = unit-sum(projectors[i] for i in S)
            basis = []
            for ix in classes:
                block = Matrix(F[np.ix_(ix,ix)].tolist())
                block = block.col_join(Matrix([[len(orbits[j]) for j in ix]]))
                B = kernel_columns(block)
                for col in range(B.cols):
                    v = [0]*t
                    for a,j in enumerate(ix):
                        v[j] = B[a,col]
                    basis.append(v)
            K = Matrix(basis).T if basis else zeros(t,0)
            C = Matrix.vstack(*(actions[i] for i in S))
            A,b = C[:,:t]*K,C[:,t:]
            f,fa = smith_factors(A),smith_factors(A.row_join(b))
            index = prod(f)//prod(fa) if len(f) == len(fa) else None
            if index is not None:
                assert prod(f) == index*prod(fa)
            print(" ",tuple(map(label,S)),"kernel rank",K.cols,
                  "Smith",f,"augmented",fa,"target order",index or "infinite",flush=True)
            if index != 1:
                continue
            c = K*lift_solution(A,b)
            u = [int(c[orb[i]]) for i in range(n)]
            # Independent square: compose permutations directly, without R or P.
            sq = [0]*n
            for j,aj in enumerate(u):
                if aj:
                    y = G.g[j]
                    yi = inverse(y)
                    for i,ai in enumerate(u):
                        sq[G.idx[compose(compose(y,G.g[i]),yi)]] += ai*aj
            assert sq == u and sum(u) == 0 and any(u)
            print("CERTIFICATE:",G.name,"x triangleleft y = y x y^-1")
            print("Nonzero H-orbits (representative images, size, coefficient):",
                  [(G.g[o[0]],len(o),int(c[j])) for j,o in enumerate(orbits) if c[j]])
            print("u in lexicographic image-tuple order:",u)
            print("independent square in the same order:",sq,flush=True)
            return True
    return False

def run():
    perms = list(permutations(range(5)))
    G = Group("A5",[p for p in perms if sign(p) == 1])
    c5 = G.idx[(1,2,3,4,0)]
    c3 = G.idx[(1,2,0,3,4)]
    C3 = G.subgroup((c3,))
    H = frozenset(i for i in range(G.n) if G.conj[i,c3] in C3)
    s = min(H-C3)
    for K,gens in [(G.subgroup((c5,)),(c5,)),(H,(c3,s))]:
        if search(G,K,gens):
            return
    gl = [(0,a,b,a^b,c,a^c,b^c,a^b^c)
          for a,b,c in permutations(range(1,8),3) if c != a^b]
    assert len(gl) == 168
    for G in [Group("S5",perms),Group("PSL2(7)=GL3(2)",gl)]:
        sub = G.subgroups_up_to_conjugacy()
        mf = [(H,gens) for H,gens in sub if max(fixed_dims(G,H)) == 1]
        print(G.name,"subgroup conjugacy classes",len(sub),
              "multiplicity-free classes",len(mf),flush=True)
        for H,gens in mf:
            if search(G,H,gens):
                return
    print("All stated symmetry-restricted systems infeasible.")

run()
```

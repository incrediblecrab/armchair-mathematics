```python
from itertools import permutations, product
from collections import Counter

# Odd class length forces the centralizer to contain a conjugate of
# ANY specified 2-subgroup B of T. Enumerate its projective centralizer
# across all diagonal, field and graph sectors, then grow exact T-orbits.
# Classes exceeding 513 can be stopped at the 514th distinct matrix.
def scan(d,q):
    if q==9:
        p,f=3,2
        def add0(a,b):
            return (a%3+b%3)%3+3*((a//3+b//3)%3)
        def mul0(a,b):
            x,y=a%3,a//3
            z,w=b%3,b//3
            return (x*z-y*w)%3+3*((x*w+y*z)%3)
    else:
        p,f=q,1
        def add0(a,b): return (a+b)%q
        def mul0(a,b): return a*b%q
    A=[[add0(a,b) for b in range(q)] for a in range(q)]
    U=[[mul0(a,b) for b in range(q)] for a in range(q)]
    neg=[a.index(0) for a in A]
    inv=[0]+[u.index(1) for u in U[1:]]
    frob=[list(range(q))]
    if f==2:
        frob.append([U[U[a][a]][a] for a in range(q)])
    I=tuple(int(i==j) for i in range(d) for j in range(d))
    def norm(m):
        v=next(x for x in m if x)
        return tuple(m) if v==1 else tuple(U[inv[v]][x] for x in m)
    def mm(a,b):
        out=[0]*(d*d)
        for i in range(d):
            for k in range(d):
                v=a[i*d+k]
                if v:
                    for j in range(d):
                        ij=i*d+j
                        out[ij]=A[out[ij]][U[v][b[k*d+j]]]
        return tuple(out)
    def mi(m):
        rows=[list(m[i*d:i*d+d]+I[i*d:i*d+d]) for i in range(d)]
        for i in range(d):
            k=next(k for k in range(i,d) if rows[k][i])
            rows[i],rows[k]=rows[k],rows[i]
            rows[i]=[U[inv[rows[i][i]]][x] for x in rows[i]]
            for k in range(d):
                if k!=i and rows[k][i]:
                    v=neg[rows[k][i]]
                    rows[k]=[A[x][U[v][y]] for x,y in zip(rows[k],rows[i])]
        return tuple(x for r in rows for x in r[d:])
    def tr(m):
        return tuple(m[j*d+i] for i in range(d) for j in range(d))
    def gam(m,j,g):
        t=tr(mi(m)) if g else m
        return tuple(frob[j][v] for v in t) if j else t
    # In a common sector gamma, conjugation of x*gamma by y*gamma
    # has matrix y gamma(x) gamma(y)^{-1}, modulo scalars.
    def same(y,x,j,g):
        return norm(mm(mm(y,gam(x,j,g)),mi(gam(y,j,g))))
    edges=[(i,(i+1)%d,a) for i in range(d) for a in ([1,3] if f==2 else [1])]
    def step(x,edge,j,g):
        i,k,a=edge
        y=list(x)
        for h in range(d):
            t=i*d+h
            y[t]=A[y[t]][U[a][y[k*d+h]]]
        b=frob[j][a]
        c,bcol,v=(i,k,neg[b]) if not g else (k,i,b)
        for h in range(d):
            t=h*d+bcol
            y[t]=A[y[t]][U[v][y[h*d+c]]]
        return norm(y)
    def blocksize(acts):
        n=len(acts[0])
        seen=bytearray(n*n)
        for b in range(1,n):
            if seen[b]: continue
            todo=[b]
            seen[b]=1
            par=list(range(n))
            def root(i):
                while i!=par[i]:
                    par[i]=par[par[i]]
                    i=par[i]
                return i
            for v in todo:
                h,k=divmod(v,n)
                par[root(h)]=root(k)
                for a in acts:
                    u,w=a[h],a[k]
                    v=min(u,w)*n+max(u,w)
                    if not seen[v]:
                        seen[v]=1
                        todo.append(v)
            bsize=sum(root(i)==root(0) for i in range(n))
            if bsize<n: return bsize
        return None
    def dense(table):
        n=len(table)
        assert all(sorted(row)==list(range(n)) for row in table)
        assert all(sorted(col)==list(range(n)) for col in zip(*table))
        rows=[1<<i for i in range(n)]
        for i in range(n):
            rows[table[0][i]]^=1<<i
            rows[table[i][0]]^=1<<i
        piv={}
        for r in rows+[1]:
            while r:
                k=r.bit_length()-1
                if k not in piv:
                    piv[k]=r
                    break
                r^=piv[k]
        dim=n-len(piv)
        if dim>14:
            print("LARGE KERNEL",dim)
            return
        words=[0]
        for i in range(n):
            if i in piv: continue
            v=1<<i
            for k in sorted(piv):
                if (v&piv[k]).bit_count()%2: v^=1<<k
            words += [x^v for x in words]
        targets=[x for x in words if x.bit_count()==(n-1)//2]
        hits=0
        for x in targets:
            u=[0]+[2*((x>>i)&1)-1 for i in range(1,n)]
            sq=[0]*n
            for i,row in enumerate(table):
                for k,v in enumerate(row):
                    sq[v]+=u[i]*u[k]
            if sq==u:
                assert sum(u)==0 and any(u)
                hits+=1
                print("WITNESS",table,u,sq)
        print("kernel,weight words,integer matches",dim,len(targets),hits)
    if p==2:
        # B=upper unitriangular. Commuting with all I+aE_ik forces
        # inner matrix scalar + vE_(1,d), and testing a rules out field.
        # Graph interchanges image and coimage: E_12,E_13 have common
        # image but their transposes do not. Only q=2 is needed below.
        m=list(I)
        m[d-1]=1
        seeds=[(tuple(m),0,0)]
    else:
        # B consists of determinant-one signed permutation matrices over
        # a dyadic permutation 2-group. Even diagonal signs have distinct
        # natural characters, so their projective centralizer is monomial.
        # Both field and graph automorphisms fix these signed matrices.
        ids=tuple(range(d))
        B=[]
        for i in range(1,d):
            B.append((ids,tuple(neg[1] if k in (0,i) else 1 for k in ids)))
        sz=1
        while 2*sz<=d:
            for start in range(0,d-2*sz+1,2*sz):
                h=list(ids)
                for i in range(start,start+sz):
                    h[i],h[i+sz]=h[i+sz],h[i]
                B.append((tuple(h),tuple(neg[1] if i==0 and sz%2 else 1 for i in ids)))
            sz*=2
        def comm(pi,a,h,b):
            if any(pi[h[i]]!=h[pi[i]] for i in ids): return False
            t=U[U[b[0]][a[h[0]]]][inv[U[a[0]][b[pi[0]]]]]
            return all(U[b[i]][a[h[i]]]==U[t][U[a[i]][b[pi[i]]]] for i in ids)
        seeds=[]
        ones=(1,)*d
        for pi in permutations(ids):
            if not all(comm(pi,ones,h,b) for h,b in B[:d-1]): continue
            for tail in product(range(1,q),repeat=d-1):
                a=(1,)+tail
                if not all(comm(pi,a,h,b) for h,b in B[d-1:]): continue
                m=[0]*(d*d)
                for i in ids: m[pi[i]*d+i]=a[i]
                for j in range(f):
                    for g in range(2):
                        if j or g or tuple(m)!=I:
                            seeds.append((norm(m),j,g))
    known={}
    stats=Counter()
    for s,j,g in seeds:
        seen=known.setdefault((j,g),set())
        if s in seen: continue
        X=[s]
        ix={s:0}
        large=False
        for x in X:
            for edge in edges:
                y=step(x,edge,j,g)
                if y in seen:
                    # Previously visited class. Could be truncated, but
                    # every truncated class was certified >513.
                    large=True
                    break
                if y not in ix:
                    ix[y]=len(X)
                    X.append(y)
                    if len(X)>513:
                        large=True
                        break
            if large: break
        seen.update(X)
        n=len(X)
        if large or not(65<=n<=513 and n%4==1): continue
        acts=[[ix[step(x,e,j,g)] for x in X] for e in edges]
        acts.append([ix[same(s,x,j,g)] for x in X])
        row=[ix[same(y,s,j,g)] for y in X]
        assert row[0]==0
        blk=blocksize(acts)
        stats["eligible"]+=1
        stats["primitive"]+=blk is None
        stats["primitive_latin"]+=blk is None and len(set(row))==n
        print("PSL",d,q,"field,graph",j,g,"matrix",s,"n",n,"block",blk,
              "base row image",len(set(row)),flush=True)
        if blk is None and len(set(row))==n:
            dense([[ix[same(y,x,j,g)] for y in X] for x in X])
    print("socle",d,q,"centralizer seeds",len(seeds),"results",dict(stats),flush=True)

# For characteristic 2 the transvection class size is
# (q^d-1)(q^(d-1)-1)/(q-1). Only these two parameters meet the filter.
for d,q in [(4,2),(5,2)]+[(3,q) for q in (3,5,7,9,11,13,17,19)]+[(4,q) for q in (3,5,7)]+[(5,3),(6,3)]:
    scan(d,q)
```

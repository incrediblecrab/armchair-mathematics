```python
from random import Random

def field(m):
    q = 3**m
    mod = [1,0,1] if m == 2 else [2,2,0,1]
    digits = [[i//3**j % 3 for j in range(m)] for i in range(q)]
    def enc(v):
        return sum((x % 3)*3**j for j,x in enumerate(v))
    add = [[enc([x+y for x,y in zip(a,b)]) for b in digits] for a in digits]
    neg = [enc([-x for x in a]) for a in digits]
    mul = []
    for a in digits:
        row = []
        for b in digits:
            v = [0]*(2*m-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    v[i+j] += x*y
            for i in range(len(v)-1,m-1,-1):
                for j in range(m):
                    v[i-m+j] -= v[i]*mod[j]
            row.append(enc(v[:m]))
        mul.append(row)
    inv = [0]+[row.index(1) for row in mul[1:]]
    return add,neg,mul,inv

def experiment(q,n,F):
    add,neg,mul,inv = F
    rng = Random(20261203 + 100*q + n)
    def trim(v):
        while v and v[-1] == 0:
            v.pop()
        return v
    def plus(v,w):
        out = list(v) + [0]*max(0,len(w)-len(v))
        for i,a in enumerate(w):
            out[i] = add[out[i]][a]
        return trim(out)
    def scale(v,a):
        return trim([mul[x][a] for x in v])
    def sub(v,w):
        return plus(v,scale(w,2))
    def shift(v,i):
        return [0]*i+v if v else []
    def ev(v,a):
        s = 0
        for b in reversed(v):
            s = add[mul[s][a]][b]
        return s
    def divroot(v,a):
        if not v:
            return []
        b = v[:]
        for j in range(len(b)-1,0,-1):
            b[j-1] = add[b[j-1]][mul[a][b[j]]]
        assert b[0] == 0
        return trim(b[1:])

    def propose_prefix():
        # Bias only the traversal of prefixes, never the final two-variable test.
        # Seek first column (A,C) of a transfer product with A+D=z^n.
        # For u=z^2 set D=z^p d(u), C=z^(1-p) M(u). Then C | AD-delta
        # requires M | f(d)=u^p(d^2-u^t d)+delta. Build M one root at a time.
        t,p = divmod(n,2)
        m = (n-1)//2
        s = rng.randrange(1,q)
        delta = rng.randrange(1,q) if p else neg[mul[s][s]]
        d,M,G = [],[1],[delta]  # G=f(d)/M
        for _ in range(m):
            U = shift(M,p)
            V = shift(sub(plus(d,d),[0]*t+[1]),p)
            roots = list(range(1,q))
            rng.shuffle(roots)
            for a in roots:
                u,v,g = ev(U,a),ev(V,a),ev(G,a)
                options = [b for b in range(q)
                           if add[g][mul[b][add[v][mul[u][b]]]] == 0]
                if options:
                    b = rng.choice(options)
                    break
            else:
                return None
            G = divroot(plus(G,plus(scale(V,b),scale(U,mul[b][b]))),a)
            d = plus(d,scale(M,b))
            M = plus(shift(M,1),scale(M,neg[a]))
        if not p:
            # C has an additional z factor; prescribe D(0)=s, delta=-s^2.
            d0 = d[0] if d else 0
            d = plus(d,scale(M,mul[add[s][neg[d0]]][inv[M[0]]]))
        if not d or 2*(len(d)-1)+p != n-2:
            return None
        cn = d[-1]
        D,C = [0]*(n-1),[0]*n
        D[p::2] = d
        C[1-p::2] = M
        A = sub([0]*n+[1],D)
        prefix = []
        for _ in range(n-3):
            rem = sub(A,shift(C,1))
            if len(rem) != len(A)-2:
                return None
            e = rem[-1]
            prefix.append(mul[e][inv[cn]])
            A,C = C,scale(rem,inv[e])
        return tuple(prefix)

    def finish(prefix):
        def path(edges):
            prev,cur = [1],[1]
            for e in edges:
                prev,cur = cur,plus(cur,shift(scale(prev,e),1))
            return cur
        def residual(x,y):
            c = prefix+(x,y,1)
            return sub(plus(path(c[:-1]),shift(path(c[1:-2]),1)),[1])
        A = residual(0,0)
        B,C = sub(residual(1,0),A),sub(residual(0,1),A)
        S = neg[A[1] if len(A)>1 else 0]
        for x in range(1,q):
            y = add[S][neg[x]]
            if y and not plus(A,plus(scale(B,x),scale(C,y))):
                assert not residual(x,y)
                yield prefix+(x,y,1)

    def verify(c):
        k = 2*n-4
        w = [1]
        for e in c[:-1]:
            w.append(inv[mul[e][w[-1]]])
        h = inv[mul[c[-1]][w[-1]]]
        if n%2:
            tail = [mul[v][h if j%2==0 else inv[h]] for j,v in enumerate(w)]
        else:
            assert h == neg[1]
            tail = [neg[v] for v in w]
        l,r = [0]*(k+1),[0]*(k+1)
        seen = [[],[]]
        for j,e in enumerate(w+tail):
            side,other = (r,l) if j%2 else (l,r)
            assert e != 0
            side[0] = add[side[0]][e]
            for i in range(2,k+1):
                rhs = mul[r[0]][l[i-2]] if i%4 >= 2 else mul[l[0]][r[i-2]]
                side[i] = add[rhs][neg[other[i]]]
                if i == 2:
                    l[1] = l[2]
            assert l[1] == l[2] and r[1] == 0
            assert all(add[l[i]][r[i]] == (mul[r[0]][l[i-2]] if i%4 >= 2
                                           else mul[l[0]][r[i-2]]) for i in range(2,k+1))
            seen[j%2].append(tuple(side))
        assert not any(l+r)
        for dim in [k-1,k]:
            assert all(len({v[:dim+1] for v in part}) == n for part in seen)
        return w+tail

    tried = set()
    for draw in range(1,2001):
        p = propose_prefix()
        if p is None or p in tried:
            continue
        tried.add(p)
        words = list(finish(p))
        certs = [verify(c) for c in words]
        if certs:
            print("q,n",q,n,"draws",draw,"distinct prefixes solved",len(tried),
                  "verified completions at last prefix",len(certs),
                  "weights",words[0],"increments",certs[0],flush=True)
            return
    print("q,n",q,n,"no hit (not exhaustive); distinct prefixes solved",len(tried),flush=True)

fields = {9:field(2),27:field(3)}
# n=16 over F9 is already known since 2n=4(9-1).
for n,qs in [(16,[27]),(17,[9,27]),(19,[9,27]),(20,[9,27])]:
    for q in qs:
        experiment(q,n,fields[q])
```

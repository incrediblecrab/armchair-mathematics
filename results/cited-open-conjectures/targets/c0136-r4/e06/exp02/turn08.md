```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial
from time import monotonic

# Test whether the cancellations between ranked allocations already occur
# within each fixed residue word (k_1 mod p, ..., k_q mod p).
def test(p, q, seconds):
    start = monotonic()
    s = (p-1)//2
    g = s*q

    def vp(x):
        assert x
        a = 0
        while x % p == 0:
            x //= p
            a += 1
        return a

    f = [vp(factorial(i)) for i in range(g+1)]
    v = [0]+[vp(i) for i in range(1,2*g+q+1)]

    @cache
    def best(j,h):
        if j==q:
            return f[g-h]
        return max(f[k]+v[j+1+2*(h+k)]+best(j+1,h+k)
                   for k in range(g-h+1))

    words = []
    def walk(w,h,e,r):
        j = len(w)
        if e+best(j,h)<=q:
            return
        if j==q:
            k0 = g-h
            D = factorial(k0)
            z = 0
            for i,k in enumerate(w,1):
                z += k
                D *= factorial(k)*(i+2*z)
            assert vp(D)==q+1 and e+f[k0]==q+1
            c = pow(-3,g-k0,p)*pow(2**g*(D//p**(q+1)),-1,p)%p
            sig = (k0,tuple(k%p for k in w))
            words.append((w,c,sig))
            return
        for k in range(g-h+1):
            t = r+1 if k==s else 0
            walk(w+(k,),h+k,e+f[k]+v[j+1+2*(h+k)]-(t==p),t%p)
    walk((),0,0,0)

    # Write B_k for one merger, ordered chronologically. If S on a forest
    # multiplies by sum_C X_C^(3p), then in characteristic p
    #   B_a S - S B_a = 3 B_(a+p).
    # Expand all lifts by this exact identity, and erase terms containing
    # B_s^p or B_0^p, both zero for each prescribed output forest.
    forms = defaultdict(Counter)
    for w,c,sig in words:
        form = {():c}
        for k in w:
            b,a = divmod(k,p)
            choices = [((-1,)*i+(a,)+(-1,)*(b-i),
                        (-1)**i*comb(b,i)*pow(3,-b,p)%p)
                       for i in range(b+1)]
            ff = Counter()
            for u,x in form.items():
                for h,y in choices:
                    if y:
                        ff[u+h] += x*y
            form = {u:x%p for u,x in ff.items() if x%p}
        forms[sig].update(form)

    def alive(u):
        prev,run = None,0
        for x in u:
            run = run+1 if x==prev else 1
            if run==p and x in (0,s):
                return False
            prev=x
        return True

    residual = {sig:{u:x%p for u,x in z.items() if x%p and alive(u)}
                for sig,z in forms.items()}
    mult = Counter(sig for _,_,sig in words)
    print("p,q,g:",p,q,g,"dangerous words:",len(words),
          "residue classes:",len(mult),"class-size histogram:",dict(Counter(mult.values())),
          "classes not settled by formal commutator and p-run relations:",
          sum(bool(z) for z in residual.values()),flush=True)
    if not any(residual.values()):
        return

    # Distinguish genuine cross-class cancellations from missing relations
    # among the merger operators. Nonzero evaluations certify nonzero class
    # polynomials; a zero evaluation alone does not certify a polynomial identity.
    d = next(k for k in range(2,p) if pow(k,(p-1)//2,p)==p-1)
    K = p*p
    add = [[(i%p+j%p)%p+p*((i//p+j//p)%p) for j in range(K)] for i in range(K)]
    mul = [[(i%p*(j%p)+d*(i//p)*(j//p))%p+
            p*((i%p*(j//p)+i//p*(j%p))%p) for j in range(K)] for i in range(K)]
    pw = [[1] for _ in range(K)]
    for x in range(K):
        for _ in range(3*g):
            pw[x].append(mul[pw[x][-1]][x])

    @cache
    def merge(st,k):
        cnt = Counter(st)
        out = []
        for a,b in combinations_with_replacement(cnt,2):
            c = (comb(cnt[a],2) if a==b else cnt[a]*cnt[b])%p
            z = add[a][b]
            C = mul[c][mul[z][pw[mul[z][mul[a][b]]][k]]]
            if C:
                t = list(st)
                t.remove(a)
                t.remove(b)
                t.append(z)
                out.append((tuple(sorted(t)),C))
        return out

    trie = {}
    for w,c,sig in words:
        node = trie
        for k in w:
            node=node.setdefault(k,{})
        node[None]=(c,sig)

    class Limit(Exception):
        pass

    def ev(node,states,out):
        if monotonic()-start>seconds:
            raise Limit
        if not states:
            return
        if None in node:
            c,sig=node[None]
            ((root,),z),=states.items()
            out[sig]=add[out[sig]][mul[c][mul[z][pw[root][3*sig[0]]]]]
            return
        for k,sub in node.items():
            dest=defaultdict(int)
            for st,x in states.items():
                for t,y in merge(st,k):
                    dest[t]=add[dest[t]][mul[x][y]]
            ev(sub,{t:y for t,y in dest.items() if y},out)

    try:
        for basis in [(1,p,1+p,2+p),(1,2,p+2,2*p+1),(1,p,1+p,3*p+2)]:
            st=tuple(sorted(x for i,x in enumerate(basis)
                            for _ in range((q+1)//4+(i<(q+1)%4))))
            out=defaultdict(int)
            ev(trie,{st:1},out)
            nz=[(sig,z) for sig,z in out.items() if z]
            total=0
            for sig,z in nz:
                assert residual[sig]
                total=add[total][z]
            print("F_p[t]/(t^2-d), d =",d,"leaves encoded a+p*b:",st,
                  "nonzero residue classes:",len(nz),"sum:",total,flush=True)
            assert total==0
            if nz:
                for sig,z in nz[:4]:
                    print("  (k0,residue word), class size, class residue:",
                          sig,mult[sig],z,flush=True)
                break
    except Limit:
        print("field evaluation incomplete; no inference from this evaluation",flush=True)
    finally:
        merge.cache_clear()
        best.cache_clear()

for p,q,seconds in [(5,10,40),(5,11,40),(5,14,55),(7,14,90),(7,15,50)]:
    test(p,q,seconds)
```

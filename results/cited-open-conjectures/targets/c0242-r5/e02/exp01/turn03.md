```python
from math import gcd, comb
from time import monotonic
from collections import Counter

# Partition the same endpoint search by the first pair containing a 1.
# A width cutoff in one subtree does not prevent exhausting another subtree.
def reduce_col(x, B, start=0):
    x = list(x)
    for i in range(start, 4):
        p = B[i]
        if p is not None and x[i]:
            q = x[i] // p[i]
            if q:
                for j in range(i, 4):
                    x[j] -= q*p[j]
    return tuple(x)

def insert(B, x):
    x = reduce_col(x, B)
    if not any(x):
        return B
    B = list(B)
    for i in range(4):
        b = x[i]
        if not b:
            continue
        p = B[i]
        if p is None:
            B[i] = x if b > 0 else tuple(-t for t in x)
            break
        a = p[i]
        g = gcd(a, b)
        if g == a:
            x = tuple(t - (b//a)*h for t,h in zip(x,p))
        else:
            v = pow(b//g, -1, a//g)
            u = (g-v*b)//a
            B[i] = tuple(u*h + v*t for h,t in zip(p,x))
            x = tuple((a//g)*t - (b//g)*h for h,t in zip(p,x))
    for i in reversed(range(4)):
        if B[i] is not None:
            B[i] = reduce_col(B[i], B, i+1)
    return tuple(B)

Z = (0,0,0,0)

def make_layers(n):
    N = n-1
    V = []
    c, prev = 1, 0
    for k in range(n):
        s = 1-2*(k&1)
        V.append((s*(prev+c),s*c,s*k*c,s*k*k*c))
        prev,c = c,c*(N-k)//(k+1)
    L = (n+1)//2
    rows = [None]*L
    B, g, lo, hi = (None,)*4, 0, Z, Z
    for i in reversed(range(L)):
        h = N-i
        pair = (V[i],) if i == h else (V[i],V[h])
        ng = gcd(g, *(x for v in pair for x in v))
        q = g//ng if g else 1
        vs = [tuple(x//ng for x in v) for v in pair]
        choices = [Z]+vs
        if h != i:
            choices.append(tuple(x+y for x,y in zip(*vs)))
        oldB = B
        if q != 1:
            B = tuple(None if p is None else tuple(q*x for x in p) for p in B)
        for v in vs:
            B = insert(B,v)
        # Incoming sums are in units ng. The next lattice has units g.
        rows[i] = (choices,q,oldB,lo,hi,bool(g and q == 1 and B == oldB))
        lo = tuple(q*lo[j]+sum(min(0,v[j]) for v in vs) for j in range(4))
        hi = tuple(q*hi[j]+sum(max(0,v[j]) for v in vs) for j in range(4))
        g = ng
    return rows

def subtree(rows, a, cap):
    cur = {Z:0}
    for i in range(a,len(rows)):
        choices,q,B,lo,hi,flat = rows[i]
        nxt = {}
        for s,w in cur.items():
            for e in range(int(i==a),len(choices)):
                v = choices[e]
                t = (s[0]+v[0],s[1]+v[1],s[2]+v[2],s[3]+v[3]) if e else s
                if t == Z:
                    return "hit",i+1,(w<<2)|e
                if q != 1:
                    if any(x%q for x in t):
                        continue
                    t = tuple(x//q for x in t)
                if any(x < -hi[j] or x > -lo[j] for j,x in enumerate(t)):
                    continue
                if not flat and any(reduce_col(t,B)):
                    continue
                if t not in nxt:
                    nxt[t] = (w<<2)|e
                    if len(nxt)>cap:
                        return "cut",i+1,0
        if not nxt:
            return "dead",i+1,0
        cur = nxt
    raise AssertionError("an empty interval admitted a nonzero residual")

def certify(n,a,b,w):
    K = []
    for i in reversed(range(a,b)):
        e,w = w&3,w>>2
        if e&1:
            K.append(i)
        if e&2:
            K.append(n-1-i)
    assert w == 0 and len(set(K)) == len(K) and K
    K.sort()
    terms = [(k,(-1)**(k&1)*comb(n,k)) for k in K]
    moments = tuple(sum(v*k**j for k,v in terms) for j in range(4))
    assert moments == Z
    print("HIT n",n,"selected_weights",K,"appended_bit",0,"moments",moments,flush=True)

# Check the partition itself: for every small support, its first nonzero
# pair is unique, and the per-root existence result agrees with enumeration.
for n in range(4,14):
    rows = make_layers(n)
    truth = set()
    for mask in range(1,1<<n):
        K = [k for k in range(n) if mask>>k&1]
        if all(sum((-1)**(k&1)*comb(n,k)*k**j for k in K)==0 for j in range(4)):
            truth.add(min(min(k,n-1-k) for k in K))
    observed = set()
    for a in range(len(rows)):
        st,b,w = subtree(rows,a,1<<n)
        assert st != "cut"
        if st == "hit":
            observed.add(a)
    assert truth == observed
print("partition_oracle_matches n=4..13",flush=True)

deadline = monotonic()+248
cap = 16
for n in range(8193,8205):
    if monotonic()+3 > deadline:
        print("first_unattempted_n",n,flush=True)
        break
    tic = monotonic()
    rows = make_layers(n)
    stat = Counter()
    deepest_cut = None
    longest_dead = 0
    for a in reversed(range(len(rows))):
        if not (a&15) and monotonic()>=deadline:
            break
        st,b,w = subtree(rows,a,cap)
        stat[st] += 1
        if st == "hit":
            certify(n,a,b,w)
            break
        if st == "cut" and deepest_cut is None:
            deepest_cut = a
        if st == "dead":
            longest_dead = max(longest_dead,b-a)
            stat["dead_first_step"] += (b==a+1)
    untried = len(rows)-stat["dead"]-stat["cut"]-stat["hit"]
    print("n",n,"total_first_nonzero_layers",len(rows),"width_cap_per_root",cap,
          "exhausted_roots",stat["dead"],"of_which_at_first_step",stat["dead_first_step"],
          "width_cutoffs",stat["cut"],"untried_roots",untried,
          "longest_exhaustion_layers",longest_dead,flush=True)
    if not stat["hit"]:
        core = max(untried,deepest_cut+1 if deepest_cut is not None else 0)
        print("no_nonempty_solution_supported_in_parent_interval",
              (core,n-1-core),"free_weights",max(0,n-2*core),
              "seconds",round(monotonic()-tic,2),flush=True)
    else:
        break
    del rows
```

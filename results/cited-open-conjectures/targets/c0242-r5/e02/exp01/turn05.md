```python
from math import comb, gcd, prod
from collections import Counter
from time import monotonic

# Carry actual residuals across successful block joins. A quotient match
# is only a way to find the next frontier, never a zero-sum certificate.
Z = (0, 0, 0, 0)

def red(x, B, start=0):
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
    x = red(x, B)
    if not any(x):
        return B
    B = list(B)
    for i in range(4):
        b = x[i]
        if not b:
            continue
        p = B[i]
        if p is None:
            B[i] = x if b > 0 else tuple(-z for z in x)
            break
        a = p[i]
        g = gcd(a, b)
        if a == g:
            x = tuple(t-(b//a)*s for t,s in zip(x,p))
        else:
            v = pow(b//g, -1, a//g)
            u = (g-v*b)//a
            B[i] = tuple(u*s+v*t for s,t in zip(p,x))
            x = tuple((a//g)*t-(b//g)*s for s,t in zip(p,x))
    for i in reversed(range(4)):
        if B[i] is not None:
            B[i] = red(B[i], B, i+1)
    return tuple(B)

def prep(n):
    V = []
    c,prev = 1,0
    for k in range(n):
        s = 1-2*(k&1)
        V.append((s*(prev+c), s*c, s*k*c, s*k*k*c))
        prev,c = c,c*(n-1-k)//(k+1)
    L = (n+1)//2
    g,B,lo,hi = 0,(None,)*4,Z,Z
    H = [None]*(L+1)
    H[L] = (g,B,lo,hi,0)
    for i in reversed(range(L)):
        h = n-1-i
        pair = [V[i]] if i==h else [V[i],V[h]]
        ng = gcd(g, *(x for v in pair for x in v))
        if g and g != ng:
            B = tuple(None if p is None else tuple(x*(g//ng) for x in p) for p in B)
        g = ng
        for v in pair:
            B = insert(B, tuple(x//g for x in v))
        lo = tuple(lo[j]+sum(min(0,v[j]) for v in pair) for j in range(4))
        hi = tuple(hi[j]+sum(max(0,v[j]) for v in pair) for j in range(4))
        det = g**4*prod(p[i] for i,p in enumerate(B)) if None not in B else 0
        H[i] = (g,B,lo,hi,det)
    return V,H

def allowed(t, row):
    g,B,lo,hi,_ = row
    if t == Z:
        return True
    if not g or any(x%g for x in t):
        return False
    return (all(-hi[j]<=x<=-lo[j] for j,x in enumerate(t))
            and not any(red(tuple(x//g for x in t),B)))

def add(x,y):
    return (x[0]+y[0],x[1]+y[1],x[2]+y[2],x[3]+y[3])

def one(V,H,i,cur,first,cap):
    h = len(V)-1-i
    choices = [(Z,0),(V[i],1<<i)]
    if h!=i:
        choices += [(V[h],1<<h),(add(V[i],V[h]),(1<<i)|(1<<h))]
    nxt = {}
    for s,w in cur.items():
        for v,bits in choices[first:]:
            t = add(s,v)
            if allowed(t,H[i+1]):
                nxt[t] = w|bits
                if len(nxt)>cap:
                    return None
    return nxt

def keys(rows, start, end, offsets=None, neg=False):
    K = [0]*(1<<(end-start))
    for j,(M,v,_) in enumerate(rows):
        s = [0 if offsets is None else offsets[j]]
        for x in v[start:end]:
            if neg and x:
                x = M-x
            if x:
                d = M-x
                s += [z+x if z<d else z-d for z in s]
            else:
                s += s
        bits = (M-1).bit_length()
        K = [(x<<bits)|y for x,y in zip(K,s)]
    return K

def join(V,H,i,b,cur,first,cap):
    n = len(V)
    loc = [k for j in range(i,b) for k in (j,n-1-j)]
    assert len(set(loc))==len(loc)
    cols = [V[k] for k in loc]
    ga = H[i][0]
    gb,B,lo,hi,_ = H[b]
    D = prod(p[j] for j,p in enumerate(B))
    M = D*(gb//ga)
    adj = []
    for j in range(4):
        adj.append(tuple(((D if j==h else 0)-sum(B[u][j]*adj[u][h] for u in range(j)))//B[j][j]
                         for h in range(4)))
    states = list(cur)
    vs = [tuple(x//ga for x in v) for v in cols+states]
    rows = []
    for row in adj:
        r = [sum(x*y for x,y in zip(row,v))%M for v in vs]
        g = gcd(M,*r)
        if g < M:
            rows.append((M//g, [x//g for x in r[:len(loc)]],
                         [(-x//g)%(M//g) for x in r[len(loc):]]))
    # Balance the number of right keys against |cur| times the left keys.
    cut = max(2,(len(loc)-(len(cur)-1).bit_length())//2)
    cut = min(cut,len(loc))
    lookup = {}
    for m,key in enumerate(keys(rows,cut,len(loc))):
        old = lookup.get(key)
        if old is None:
            lookup[key] = m
        elif type(old) is int:
            lookup[key] = [old,m]
        else:
            old.append(m)
    nxt = {}
    for j,s in enumerate(states):
        offsets = [r[2][j] for r in rows]
        for left,key in enumerate(keys(rows,0,cut,offsets,True)):
            if first and not (left&3):
                continue
            right = lookup.get(key)
            if right is None:
                continue
            for rm in ((right,) if type(right) is int else right):
                m = left|(rm<<cut)
                t,w = s,cur[s]
                while m:
                    bit = m & -m
                    h = bit.bit_length()-1
                    m -= bit
                    t,w = add(t,cols[h]),w|(1<<loc[h])
                if all(-hi[h]<=x<=-lo[h] for h,x in enumerate(t)):
                    nxt[t] = w
                    if len(nxt)>cap:
                        return None
    return nxt

def solve_root(V,H,a,W,cap,stats):
    cur,i = {Z:0},a
    while i<len(H)-1:
        nxt = one(V,H,i,cur,int(i==a),cap)
        b = i+1
        if nxt is None:
            options = []
            for b0 in range(i+2,min(i+W,len(H)-2)+1):
                det,prev = H[b0][-1],H[b0-1][-1]
                if not det or det==prev:
                    continue
                length = b0-i
                # Heuristic affects only the order of sound block queries.
                bits = (det//H[i][-1]).bit_length()-1
                excess = max(0,2*length+(len(cur)-1).bit_length()-bits)
                options.append((8*excess+length,b0))
            for _,b in sorted(options)[:3]:
                stats["joins"] += 1
                nxt = join(V,H,i,b,cur,i==a,cap)
                if nxt is not None:
                    stats["successful_joins"] += 1
                    break
            if nxt is None:
                return "cut",0
        if not nxt:
            return "dead",0
        if Z in nxt:
            assert nxt[Z]
            return "hit",nxt[Z]
        cur,i = nxt,b
    raise AssertionError("nonzero residual at an empty core")

# Compare complete outgoing residual *sets*, including positive matches and
# multi-state inputs, against exact unblocked expansion on small grids.
checks = positive = 0
for n in (19,30,43):
    V,H = prep(n)
    for i in range(0,(n-1)//2-4):
        b = i+3
        if H[b][-1]==0:
            continue
        # Include realizable signed incoming sums so many joins are nonempty.
        cur = {Z:0, tuple(-x for x in V[i]):0,
               tuple(-x for x in add(V[i+1],V[n-1-i])):0}
        for first in (0,1):
            ref = cur
            for j in range(i,b):
                ref = one(V,H,j,ref,int(j==i and first),10000)
            got = join(V,H,i,b,cur,first,10000)
            assert set(got)==set(ref),(n,i,first)
            positive += len(got)
            checks += 1
print("exact_join_oracle_checks",checks,"total_distinct_output_states",positive,flush=True)

deadline = monotonic()+242
n = 8194
V,H = prep(n)
L = len(H)-1
roots = list(reversed(range(L)))
for W in (6,10,14,17,19):
    counters = Counter()
    unresolved = []
    total = len(roots)
    tic = monotonic()
    for j,a in enumerate(roots):
        if monotonic()>deadline:
            unresolved.extend(roots[j:])
            counters["not_run_this_pass"] = total-j
            break
        status,w = solve_root(V,H,a,W,24,counters)
        counters[status] += 1
        if status=="cut":
            unresolved.append(a)
        elif status=="hit":
            K = [k for k in range(n) if w>>k&1]
            terms = [(k,(-1)**(k&1)*comb(n,k)) for k in K]
            moments = tuple(sum(x*k**j for k,x in terms) for j in range(4))
            assert K and moments==Z
            print("COUNTEREXAMPLE n",n,"selected_weights",K,"appended_bit",0,
                  "child_moments",moments,flush=True)
            break
    roots = unresolved
    print("n",n,"max_block",W,"checkpoint_width_cap",24,"newly_exhausted",counters["dead"],
          "budget_cutoffs_this_pass",counters["cut"],"not_run_this_pass",counters["not_run_this_pass"],
          "joins",counters["joins"],"joins_returning_complete_frontier",counters["successful_joins"],
          "unresolved_first_nonzero_layers",len(roots),"of",L,
          "deepest_unresolved",max(roots,default=-1),"seconds",round(monotonic()-tic,2),flush=True)
    if len(roots)<=150:
        print("unresolved_layers",sorted(roots),flush=True)
    if not roots or monotonic()>deadline or counters["hit"]:
        break
```

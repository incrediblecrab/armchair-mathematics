```python
from functools import cache
from math import comb, factorial
from time import monotonic

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def cat(k):
    return comb(2*k, k)//(k+1)

def W(r, q):
    a = (r+1)*factorial(2*q+r-2)
    b = factorial(q-1)*factorial(q+r)
    assert a % b == 0
    return a//b

def run(w, n, seconds):
    start = monotonic()
    chords = [(i,j) for i in range(w) for j in range(i+2,w)]
    bit = {c:1<<k for k,c in enumerate(chords)}
    @cache
    def triang(i,j):
        if j-i <= 1:
            return (0,)
        return tuple(a|b|bit.get((i,k),0)|bit.get((k,j),0)
                     for k in range(i+1,j) for a in triang(i,k) for b in triang(k,j))
    m = sorted(triang(0,w),key=lambda x:(x.bit_count(),x))
    assert m[0]==0 and len(m)==len(set(m))==cat(w-1)
    r = [w-1-x.bit_count() for x in m]
    full = (1<<len(m))-1
    cols = [0]*len(chords)
    lev = [0]*w
    for i,x in enumerate(m):
        lev[r[i]] |= 1<<i
        for k in bits(x):
            cols[k] |= 1<<i
    meet = []
    for x in m:
        z = 0
        for k in bits(x):
            z |= cols[k]
        meet.append(z)
    if n is None:
        s = [(j+1)<<j for j in range(w)]
        o = [3*v for v in s]
    else:
        q = n-w
        s = [W(j,q-1) for j in range(w)]
        o = [W(j,q)-s[j] for j in range(w)]
    def weight(x, a):
        return sum((x&L).bit_count()*v for L,v in zip(lev,a))
    total = weight(full,s)
    assert n is None or total==cat(n-3)
    pure = [x+y for x,y in zip(o,s)]
    assert weight(cols[0],pure)==total
    # If a selected trace a has <=k chords, the cliques A union
    # {b in C\A : h in b}, h in a, have average pure weight at least
    # the proposed mixed weight. Use the pure-window bound in the log.
    k = min(pure[j]//s[j] for j in set(r[1:]))
    live = sum(1<<i for i,x in enumerate(m) if x.bit_count()>k)
    adj = [a&live for a in meet]
    reward = [o[j] for j in r]
    assert all(reward[i]>=reward[i+1] for i in range(len(r)-1))
    print("START",w,n,"k",k,"eligible",live.bit_count(),"budget",total,flush=True)

    def coloring(P):
        val = 0
        while P:
            choices = P
            val += reward[(P&-P).bit_length()-1]
            while choices:
                b = choices&-choices
                i = b.bit_length()-1
                P ^= b
                choices &= ~adj[i]
        return val

    compatible = [weight(x,s) for x in meet]
    # The following bounds only delete vertices/edges that cannot belong
    # to ANY positive-gain solution. Disjoint neighborhoods always use
    # the original trace graph, including the empty trace.
    U = [total]*len(m)
    it = 0
    try:
        while live:
            it += 1
            old = live
            gone = 0
            edges = 0
            for i in bits(live):
                P = adj[i]&live
                if any(not (P&~cols[h]) for h in bits(m[i])):
                    gone |= 1<<i
                    continue
                # A nonempty common chord puts the family in the union
                # of the e-star and a compatible window chord's star.
                U[i] = min(U[i],coloring(P),weight(P,o))
                if U[i]+compatible[i]<=total:
                    gone |= 1<<i
                if i%64==0 and monotonic()-start>seconds:
                    raise TimeoutError
            live &= ~gone
            if live:
                for i in bits(live):
                    later = adj[i]&live&~((1<<(i+1))-1)
                    ci = meet[i]
                    bi = 1<<i
                    bad = 0
                    for j in bits(later):
                        if min(U[i],U[j])+weight(ci&meet[j],s)<=total:
                            bad |= 1<<j
                            adj[j] &= ~bi
                    adj[i] &= ~bad
                    edges += bad.bit_count()
                    if i%16==0 and monotonic()-start>seconds:
                        raise TimeoutError
            print("round",it,"removed vertices",gone.bit_count(),"edges",edges,
                  "left",live.bit_count(),"max U",max((U[i] for i in bits(live)),default=0),
                  "seconds",round(monotonic()-start,2),flush=True)
            if live==old and not edges:
                break
        if not live:
            print("EXHAUSTED (maximum gain 0)",w,n,flush=True)
            return
        roots = nodes = 0
        def visit(P,C,earned,cap,common,path):
            nonlocal nodes,roots
            nodes += 1
            if nodes%128==0 and monotonic()-start>seconds:
                raise TimeoutError
            room = total-weight(C,s)
            if earned>room:
                assert all(m[i]&m[j] for z,i in enumerate(path) for j in path[:z])
                print("HIT masks",[hex(m[i]) for i in path],"score",earned-room,flush=True)
                for nn in ([n] if n is not None else range(16,10001)):
                    q=nn-w
                    ss=[W(j,q-1) for j in range(w)]
                    oo=[W(j,q)-ss[j] for j in range(w)]
                    gain=sum(oo[r[i]] for i in path)-weight(full^C,ss)
                    if gain>0:
                        print("FINITE",nn,gain,cat(nn-3)+gain,flush=True)
                        break
                return True
            if cap<=room or earned+weight(P,o)<=room:
                return False
            branches=P
            if path and common:
                cover=max((P&cols[h] for h in bits(common)),key=int.bit_count)
                branches=P^cover
                if not branches:
                    return False
            rem=P
            budget=room-earned
            while rem:
                val=reward[(rem&-rem).bit_length()-1]
                if budget<val:
                    break
                budget-=val
                choices=rem
                while choices:
                    b=choices&-choices
                    rem^=b
                    choices &= ~adj[b.bit_length()-1]
            if rem.bit_count()<branches.bit_count():
                branches=rem
            for i in bits(branches):
                if not path:
                    roots+=1
                P ^= 1<<i
                if visit(P&adj[i],C&meet[i],earned+reward[i],min(cap,U[i]),
                         common&m[i],path+(i,)):
                    return True
            return False
        hit=visit(live,full,0,total,(1<<len(cols))-1,())
        print("HIT" if hit else "EXHAUSTED (maximum gain 0)",w,n,
              "nodes",nodes,"roots",roots,flush=True)
    except TimeoutError:
        print("PARTIAL",w,n,"round",it,"live",live.bit_count(),"sec",
              round(monotonic()-start,2),flush=True)

for n in (16,None):
    for w in (9,10):
        run(w,n,64)
```

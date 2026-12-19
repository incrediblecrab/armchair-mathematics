```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import signal, time
from pysat.solvers import Solver

def bits(x):
    while x:
        h=x&-x
        yield h.bit_length()-1
        x^=h

def parts(n,k=1):
    if not n:
        yield ()
    for i in range(k,n+1):
        for t in parts(n-i,i):
            yield (i,)+t

@lru_cache(None)
def tables(n):
    N=1<<n
    pair={1<<i|1<<j:1<<k for k,(i,j) in enumerate(combinations(range(n),2))}
    q=[sum(v for m,v in pair.items() if m&s==m) for s in range(N)]
    return pair,q

def pmap(g):
    ret=[0]
    for i in g:
        ret += [x|1<<i for x in ret]
    return ret

def halves(a,b):
    pair,q=tables(a)
    for sz in parts(a):
        if sum(i*j for i,j in combinations(sz,2))<b:
            continue
        cls=tuple(((1<<v)-1)<<sum(sz[:i]) for i,v in enumerate(sz))
        opts=[s for s in range(1<<a) if q[s] and all((s&c).bit_count()<=1 for c in cls)]
        req=sum(v for m,v in pair.items() if m in opts)
        by={e:[s for s in opts if q[s]&e] for e in pair.values()}
        aut=[]
        for g in permutations(range(a)):
            f=pmap(g)
            if set(f[c] for c in cls)==set(cls):
                aut.append((g,f))
        seen=set()
        def pack(rows,j,bins,used):
            if len(bins)+len(rows)-j<b:
                return
            if j==len(rows):
                sig=tuple(sorted(tuple(sorted(t)) for t in bins))
                if sig in seen:
                    return
                stab=[]
                for g,f in aut:
                    image=[tuple(sorted(f[m] for m in t)) for t in sig]
                    key=tuple(sorted(image))
                    seen.add(key)
                    if key==sig:
                        stab.append((g,pmap(tuple(sig.index(t) for t in image))))
                yield cls,sig,stab
                return
            m=rows[j]
            for i in range(len(bins)):
                if not used[i]&m:
                    used[i]^=m; bins[i].append(m)
                    yield from pack(rows,j+1,bins,used)
                    used[i]^=m; bins[i].pop()
            if len(bins)<b:
                yield from pack(rows,j+1,bins+[[m]],used+[m])
        def cover(left,rows,degs,numedges):
            if len(rows)+left.bit_count()<b or numedges+2*max(0,b-len(rows))>a*(b-2):
                return
            if not left:
                yield from pack(rows,0,[],[])
                return
            for m in by[left&-left]:
                if q[m]&left==q[m] and all(degs[i]<b-2 for i in bits(m)):
                    ds=tuple(d+((m>>i)&1) for i,d in enumerate(degs))
                    yield from cover(left^q[m],rows+(m,),ds,numedges+m.bit_count())
        yield from cover(req,(),(0,)*a,0)

@lru_cache(None)
def bins_for(m):
    if not m:
        return ((),)
    h=m&-m
    r=m^h
    out=list(bins_for(r))
    s=r
    while s:
        for t in bins_for(r^s):
            out.append((s|h,)+t)
        s=(s-1)&r
    return tuple(out)

def complete(a,b,rc,rs,stab):
    pair,q=tables(b)
    k=len(pair)
    allowed=[(1<<b)-1 for _ in range(a)]
    for j,row in enumerate(rs):
        for m in row:
            for i in bits(m):
                allowed[i]^=1<<j
    # Exact-cover columns: blue pairs, blue class memberships, red centers.
    rows=[]; meta=[]
    for s in range(1,1<<b):
        rows.append(q[s]|(s<<k)); meta.append((-1,s))
    for i,m in enumerate(allowed):
        for t in bins_for(m):
            if t:
                rows.append(sum(q[s] for s in t)|(1<<(k+b+i)))
                meta.append((i,tuple(sorted(t))))
    ncol=k+b+a
    columns=[0]*ncol
    for j,row in enumerate(rows):
        for h in bits(row):
            columns[h]|=1<<j
    conflict=[]
    for row in rows:
        mask=0
        for h in bits(row):
            mask|=columns[h]
        conflict.append(mask)
    done=set()
    def exact(cols,avail,sel):
        if not cols:
            bc=[]; bs=[None]*a
            for j in sel:
                i,t=meta[j]
                if i<0: bc.append(t)
                else: bs[i]=t
            sig=tuple(bs)
            if sig not in done:
                for g,f in stab:
                    image=[None]*a
                    for i,t in enumerate(bs):
                        image[g[i]]=tuple(sorted(f[s] for s in t))
                    done.add(tuple(image))
                yield a,b,rc,rs,tuple(sorted(bc)),sig
            return
        best=None; nbest=len(rows)+1
        for h in bits(cols):
            options=columns[h]&avail
            n=options.bit_count()
            if not n:
                return
            if n<nbest:
                best,nbest=options,n
        for j in bits(best):
            yield from exact(cols^rows[j],avail&~conflict[j],sel+(j,))
    yield from exact((1<<ncol)-1,(1<<len(rows))-1,())

def getlines(obj):
    a,b,rc,rs,bc,bs=obj
    p=1<<(a+b)
    L=[p|s for s in rc]+[p|(s<<a) for s in bc]
    L += [s|(1<<(a+j)) for j,row in enumerate(rs) for s in row]
    L += [(s<<a)|(1<<i) for i,row in enumerate(bs) for s in row]
    n=a+b+1
    for i,j in combinations(range(n),2):
        s=(1<<i)|(1<<j)
        count=sum((l&s)==s for l in L)
        assert count<=1
        if not count:
            L.append(s)
    return n,L

def orientation(n,L):
    # A parity expression has a constant in bit 0 and unknown signs in higher bits.
    # Sign 0 is positive. None denotes a zero bracket.
    chi={}; basis={}; gauge={}; nr=0
    def insert(row,bs):
        while row>1:
            h=row.bit_length()-1
            if h not in bs:
                bs[h]=row
                return 0
            row^=bs[h]
        return row
    for i,j,k in combinations(range(n),3):
        m=(1<<i)|(1<<j)|(1<<k)
        x=None
        if not any((l&m)==m for l in L):
            nr+=1
            x=1<<nr
            u=m<<1
            old=len(gauge)
            insert(u,gauge)
            if len(gauge)>old:
                insert(x,basis)
        for u,v,w in ((i,j,k),(j,k,i),(k,i,j)):
            chi[u,v,w]=x
            chi[u,w,v]=None if x is None else x^1
    constraints=[]
    for s in range(n):
        for a,b,c,d in combinations((i for i in range(n) if i!=s),4):
            q=[]
            for i,j,k,l,v in ((a,b,c,d,0),(a,c,b,d,1),(a,d,b,c,0)):
                x,y=chi[s,i,j],chi[s,k,l]
                if x is not None and y is not None:
                    q.append(x^y^v)
            if len(q)==1:
                return "support_no"
            if len(q)==2 and insert(q[0]^q[1]^1,basis):
                return "parity_no"
            if len(q)==3:
                constraints.append((q[0]^q[1],q[0]^q[2]))
    piv=sorted(basis,reverse=True)
    @lru_cache(None)
    def reduce(x):
        for h in piv:
            if x>>h&1:
                x^=basis[h]
        return x
    cnf=[[1]]
    aux=nr+1
    @lru_cache(None)
    def lit(x):
        nonlocal aux
        if x&1: return -lit(x^1)
        if not x: return -1
        lo=x&-x
        u=lo.bit_length()
        if x==lo: return u
        v=lit(x^lo)
        aux+=1
        z=aux
        cnf.extend([[-u,-v,-z],[u,v,-z],[u,-v,z],[-u,v,z]])
        return z
    for x,y in constraints:
        x,y=reduce(x),reduce(y)
        if x==1 or y==1 or x^y==1: continue
        if x==0 and y==0: return "parity_no"
        cnf.append([lit(x),lit(y)])
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        return "orientable" if solver.solve() else "sat_no"

print("controls",orientation(5,[3]),orientation(7,
      [sum(1<<i for i in t) for t in combinations(range(7),3)
       if (t[0]+1)^(t[1]+1)^(t[2]+1)==0]),flush=True)
class Expired(Exception): pass
def stop(*unused): raise Expired
signal.signal(signal.SIGALRM,stop)
start_all=time.monotonic()
for a,b,sec in [(4,4,5),(4,5,5),(4,6,5),(5,5,18),(5,6,32),(5,7,32),(6,6,110),(5,8,25),(6,7,65)]:
    start=time.monotonic()
    seconds=min(sec,int(285-(start-start_all)))
    if seconds<=0: break
    signal.alarm(seconds)
    counts=Counter()
    status="complete"
    try:
        for rc,rs,stab in halves(a,b):
            counts['halves']+=1
            for obj in complete(a,b,rc,rs,stab):
                counts['covers']+=1
                n,L=getlines(obj)
                if sum(3-l.bit_count() for l in L)<3:
                    continue
                counts['Melchior']+=1
                res=orientation(n,L)
                counts[res]+=1
                if res=="orientable" and counts[res]<=12:
                    print("ORIENTED",repr(obj),flush=True)
    except Expired:
        status="partial"
    finally:
        signal.alarm(0)
    print("SIZES",a,b,status,dict(counts),round(time.monotonic()-start,2),flush=True)
```

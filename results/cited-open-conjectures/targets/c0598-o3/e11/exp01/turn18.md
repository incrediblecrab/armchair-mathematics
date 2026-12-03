```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(it): return sum(1<<i for i in set(it))
def add(h,t): return tuple(a|((t>>i&1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle=tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j&1)<<k for k,(i,j) in enumerate(cb(S,2)))

b1={};b2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    h=[0]*6
    for i,j in zip(p,p[1:]):h[i]|=1<<j;h[j]|=1<<i
    b1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    b2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))
def groups(u,cols,S):
    a=[u]
    for i in S:a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a
@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n:return (0,)
    old=traces(tuple(v%(1<<(n-1)) for v in h[:-1]))
    T=old+tuple(v|(1<<(n-1)) for v in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,);bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad:u &= ~g[a]
    return tuple(T[i] for i in bits(u))
def components(h,S):
    out=[]
    while S:
        a=S&-S
        while True:
            b=a
            for i in bits(a):b|=S&h[i]
            if a==b:break
            a=b
        out.append(a);S &= ~a
    return out

def compute(h,req,log=True):
    n=len(h);pm=(1<<n)-1;T=traces(h);nt=len(T);U=(1<<nt)-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    ok=[[U]*nt for _ in range(2)]
    for S in cb(range(n),4):
        k=key(h,S)
        if all(k not in b for b in b2):continue
        g=groups(U,cols,S)
        for e in range(2):
            f=[0]*16
            for a,b in b2[e].get(k,()):f[a]|=g[b]
            for a,v in enumerate(f):
                if v:
                    for i in bits(g[a]):ok[e][i]&=~v
    R=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
    R.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1])))
    C=list(cr(range(n),3));idx={c:i for i,c in enumerate(C)}
    nb=[tuple(bits(a|1<<i)) for i,a in enumerate(h)]
    M=[{idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))} for c in C]
    full=(1<<(n+nt))-1;W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
    for j,c in enumerate(C):
        if len(set(c))<3:continue
        A=mask(c)
        if any(h[i]&A for i in c):continue
        L=[[i for i in range(n) if i not in c and h[i]&A==A^(1<<v)] for v in c]
        for B in product(*L):
            b=mask(B)
            if any(h[i]&b for i in B):continue
            W[j]&=~mask(r for r in bits(W[j]) if ((h[r] if r<n else T[r-n])&b).bit_count()==2)
    if any(not W[idx[c]]>>r&1 for c,r in req):return "closed",None
    with Solver(name='g4') as s:
        top=nt
        def var():
            nonlocal top
            top+=1
            return top
        put=s.add_clause
        for i in range(nt):
            for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):put([-i-1,-j-1])
        sv=[{r:var() for r in bits(w)} for w in W]
        ds=set()
        for c,r in req:
            j=idx[c];put([sv[j][r]])
            for d in M[j]:
                a=W[d]&R[r]
                if not a&pm:ds.add((C[d],a>>n))
        for j,row in enumerate(sv):
            put(list(row.values()))
            if not W[j]&pm:ds.add((C[j],W[j]>>n))
            for r,v in row.items():
                if r>=n:put([-v,r-n+1])
        if log:
            for size in (5,6):
                for S in cb(range(n),size):
                    A=mask(S); co=components(h,A)
                    missed=mask(i for i,a in enumerate(h) if not (a|1<<i)&A)
                    u=U
                    for j in S:u &= ~cols[j]
                    if size==6:
                        if not missed and len(co)==1:
                            put([i+1 for i in bits(u)]);ds.add((None,u))
                    else:
                        for i,t in enumerate(T):
                            if not missed&~t and all(t&a for a in co):
                                put([-i-1]+[z+1 for z in bits(u&ok[0][i])])
        for i,a in enumerate(h):
            if not a:put([z+1 for z in bits(cols[i])]);ds.add((None,cols[i]))
        # When structural unit propagation already closes the branch, skip
        # construction of the unrestricted pinned-move implication table.
        if not s.solve():return "closed",None
        for d,row in enumerate(sv):
            aux={}
            for c in M[d]:
                if c==d:continue
                for r,v in sv[c].items():
                    a=W[d]&R[r];w=aux.get(a)
                    if w is None:
                        if a.bit_count()==1:w=row[a.bit_length()-1]
                        else:
                            w=var();put([-w]+[row[z] for z in bits(a)])
                        aux[a]=w
                    put([-v,w])
        if not s.solve():return "closed",None
        best=None; cache={}
        for tag,D in sorted(ds,key=lambda p:(p[1].bit_count(),p[0] or (),p[1]))[:40]:
            live=[]
            for i in bits(D):
                lit=i+1 if tag is None else sv[idx[tag]][n+i]
                if lit not in cache:cache[lit]=s.solve(assumptions=[lit])
                if cache[lit]:live.append(T[i])
                if best and len(live)>=len(best[1]):break
            else:
                best=(tag,tuple(live))
                if len(live)<=1:break
        return "split",best

def search(label,h,req,seconds,depth):
    st=monotonic();stack=[(h,req,())];openends=[];closed=0;nodes=0
    while stack and monotonic()-st<seconds:
        k,q,trail=stack.pop();nodes+=1
        status,b=compute(k,q)
        if status=="closed":
            closed+=1
            print(label,"closed",trail,flush=True)
            continue
        tag,opts=b
        print(label,"split",trail,tag,opts,flush=True)
        if len(trail)>=depth or len(opts)>8:
            openends.append((trail,b));continue
        for t in reversed(opts):
            stack.append((add(k,t),q+([(tag,len(k))] if tag is not None else []),trail+(t,)))
    done=not stack and not openends
    print(label,"complete exclusion",done,"nodes",nodes,"closed",closed,
          "pending",[tr for k,q,tr in stack],"frontier",openends[:4],
          "seconds",round(monotonic()-st,2),flush=True)
    return done

root=((1,2,3),5);ev=((0,2,4),6);od=((1,3,5),7)
h0=add(add(cycle,42),64)
# Without root/5, exclusion of 128 is reusable under every parity-preserving
# rotation. The 172 branch was already excluded with odds/7 alone (turn 16).
rootless=search("empty/128 without root",add(h0,128),[ev,od,((0,1,6),8)],46,6)

def reflect(i): return (4-i)%6 if i<6 else i
def trans(t,f):return mask(f(i) for i in bits(t))
h1=add(add(cycle,42),85)
z=242; other=trans(z,reflect)
assert other==233
dst=(0,2,3);mirror=tuple(sorted(map(reflect,dst)))
assert mirror==(1,2,4) and tuple(sorted(map(reflect,root[0])))==root[0] and reflect(5)==5
# Both winning demands originate at root/5, NOT at odds/7. They are
# simultaneous because the full pinned history is reflection-invariant.
# Previous exclusions 162,178,226 isolate 242; 178 uses the domination log.
h=add(h1,z)
reflected=[a for a in traces(h) if a&255==other]
print("reflected triple-trace witnesses",mirror,reflected,flush=True)
for a in reflected:
    search("full/242 reflected "+str(a),add(h,a),[root,ev,od,(dst,8),(mirror,9)],45,3)

if rootless:
    # Each rotated odds/7 move must produce a vertex of the corresponding
    # rotated trace 164. The three traces are distinct on the original pins.
    def rot(i):return (i+2)%6 if i<6 else i
    ts=[164,trans(164,rot),trans(trans(164,rot),rot)]
    cs=[(0,1,6),(2,3,6),(4,5,6)]
    nodes=[(h0,[root,ev,od],())]
    for t,c in zip(ts,cs):
        nodes=[(add(k,a),q+[(c,len(k))],tr+(a,)) for k,q,tr in nodes
               for a in traces(k) if a&255==t]
    print("rotated empty-trace simultaneous witnesses",ts,[tr for k,q,tr in nodes],flush=True)
    for k,q,tr in nodes:
        search("empty rotated "+str(tr),k,q,max(5,72//len(nodes)),2)
```

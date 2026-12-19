```python
from itertools import combinations, product
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

start = monotonic()
deadline = start + 282
n = 26
V = range(n)
pairs = list(combinations(V, 2))

# At a tight root v use the actual longest-path ranks on its 20 red
# neighbours. Forward and backward ranks each have multiplicities 4^5,
# and their sum at a neighbour is <=6, hence exactly 6 everywhere.
#
# NEW: if vw is blue, at least one arc from v to w has NO red two-edge
# detour. Otherwise, in clockwise order from v, let a be the maximum
# forward rank of a red neighbour before w joined red to w, and b the
# minimum such rank after w. Prefix and suffix red paths joined at w
# have a+1+(6-b) vertices other than v. If this is >=6, shorten the
# prefix/suffix to exactly six, retaining w and its two flanking
# neighbours. All possible endpoints are red neighbours of v: an MC7.
# Thus b>=a+2. ALL four vertices of rank a+1 must then be blue to w,
# which together with their blue K4 makes a blue K5. Contradiction.
#
# On the detour-free arc, every red neighbour of v is blue to w.
# That arc therefore cannot contain an entire rank class. Compute the
# maximum possible initial/final segment without an entire class.

words = [set() for _ in range(21)]
buf = bytearray(20)
for head in product(range(5), repeat=5):
    if any(x<y for x,y in zip(head,head[1:])): continue
    p=sum(head)
    cut=20-p
    def walk(i,c,m,cross,bad):
        if i==cut and cross is None:
            walk(i,(0,)*5,(0,)*5,tuple(sum(m[:r+1]) for r in range(5)),bad)
            return
        if i==20:
            words[p].add(bytes(buf[cut:]+buf[:cut]))
            return
        for r in range(5):
            if c[r]>=(4 if cross is None else head[r]) or (r and c[r]==c[r-1]):
                continue
            col=sum(m[r:]) | (cross[r] if cross is not None else 0)
            if bad & (col & (col-1)): continue
            cc,mm=list(c),list(m)
            cc[r]+=1
            mm[r]|=1<<i
            buf[i]=r
            walk(i+1,tuple(cc),tuple(mm),cross,
                 bad | (col ^ (1<<(col.bit_length()-1)) if col else 0))
    walk(0,head,(0,)*5,None,0)

allwords=set.union(*words)
def free_prefix(w):
    c=[0]*5
    for i,r in enumerate(w):
        c[r]+=1
        if c[r]==4: return i
front=max(free_prefix(w) for w in allwords)
back=max(free_prefix(w[::-1]) for w in allwords)
radius=max(front,back)+5   # <=4 intermediate blue neighbours, plus final edge
assert sum(map(len,words))==1485 and 2*radius<n
print("max red neighbours on a K4-free prefix/suffix:",front,back,
      "tight blue edge radius:",radius,flush=True)

F=[]
nv=0
def new():
    global nv
    nv+=1
    return nv
no=new()
F.append([-no])
def OR(xs):
    if not xs: return no
    if len(xs)==1: return xs[0]
    z=new()
    F.extend([[-x,z] for x in xs])
    F.append([-z,*xs])
    return z
def total(xs,k):
    if len(xs)<2: return list(xs)
    mid=len(xs)//2
    a,b=total(xs[:mid],k),total(xs[mid:],k)
    o=[new() for _ in range(min(k,len(xs)))]
    for i in range(len(a)+1):
        for j in range(min(len(b),len(o)-i)+1):
            t=i+j
            if t:
                F.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[o[t-1]])
            if t<len(o):
                F.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-o[t]])
    return o
def exact(o,k):
    return ([o[k-1]] if k else [])+([-o[k]] if k<len(o) else [])

X,R,G={},{},{}
for u,v in pairs:
    x=X[u,v]=X[v,u]=new()
    g=[new() for _ in range(5)]
    F.append([x,*g])
    F.extend([[-a,-b] for a,b in combinations([x,*g],2)])
    for i,j,gs in ((u,v,g),(v,u,g[::-1])):
        R[i,j]=gs
        G[i,j]=[-x]+[OR(gs[k:]) for k in range(1,5)]
for a,b,c in combinations(V,3):
    for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
        for t in range(5):
            F.append([X[k,i],-G[i,j][t],-G[j,k][4-t]])

for a,b,c,d,e in combinations(V,5):
    F.append([-X[a,e],-X[b,e],-X[b,d],-X[c,d]])
P={}
for i in V:
    for j in range(i+1,n):
        P[i,j,1]=-X[i,j]
        for h in range(2,min(5,j-i)+1):
            z=P[i,j,h]=new()
            for u in range(i+h-1,j):
                F.append([-P[i,u,h-1],X[u,j],z])
        for u in range(i+5,j):
            F.append([-P[i,u,5],X[u,j],X[i,j]])
for s in combinations(V,7):
    if all((s[i]-s[i-1])%n>=3 for i in range(7)):
        F.append([X[s[i-1],s[i]] for i in range(7)])

D,sz=[],[]
for v in V:
    cw=[(v+j)%n for j in range(1,n)]
    d=total([X[v,u] for u in cw],20)
    D.append(d)
    F.extend([[d[4]],[-d[19]]])
    vs=[]
    for r in range(5):
        z=total([R[v,u][r] for u in cw],5)
        F.extend([[-z[4]],[d[5],z[3]]])
        vs.append(z)
    sz.append(vs)

# Any valid five-level strict ranking agrees with longest-path rank at
# a tight root: it dominates it pointwise and has the same rank sum.
# Thus the lemma and its local K4-free tests also apply to these labels.
nold=len(F)
for v in V:
    hi=D[v][5]
    for w in V:
        if w==v: continue
        d=(w-v)%n
        t=min(d,n-d)
        x=X[v,w]
        if t>radius:
            F.append([hi,-x])
            continue
        step=1 if d==t else -1
        arc=[(v+step*j)%n for j in range(1,t)]
        for u in arc:
            F.append([hi,-x,X[v,u],X[u,w]])
        for r in range(5):
            if len(arc)>=4:
                o=total([R[v,u][r] for u in arc],4)
                F.append([hi,-x,-o[3]])
print("detour/rank propagation clauses",len(F)-nold,flush=True)

# Split the actual incident word into clockwise near and far ends.
# A blue blank at position i must pass the no-full-class test on the
# short arc; filter it in the language itself, not just afterwards.
# Positions count ALL neighbours, ranks count only red neighbours.
trie={}
for p,ws in enumerate(words):
    for word in sorted(ws):
        t=trie
        # Encode on each red symbol whether the prefix or suffix up to
        # that gap already contains a complete class. Use separate
        # terminal symbols for prefix/suffix flags on blue transitions
        # via state annotations below.
        for r in (*word[:p],5,*word[p:]):
            t=t.setdefault(r,{})
intern,table={},[]
def merge(t):
    k=tuple((a,merge(q)) for a,q in sorted(t.items()))
    if k not in intern:
        intern[k]=len(table)
        table.append(dict(k))
    return intern[k]
root=merge(trie)
# Every accepted clockwise word starts with rank 1 and ends with 5.
# Ballot implies the first complete class is 1, and the last complete
# class when scanning in reverse is 5. Track only these two counts.
for v in V:
    cut=25-v
    layers=[{} for _ in range(25)]
    outs=[[] for _ in range(25)]
    @lru_cache(None)
    def diagram(i,q,ones,fives):
        if i==cut:
            q=table[q].get(5,-1)
            if q<0: return -1
        if i==25: return 0 if q==0 else -1
        possible=[(r,u) for r,u in table[q].items() if r!=5]
        if (i+1<=radius and ones<4) or (25-i<=radius and fives>0):
            possible.append((6,q))
        nxt=[]
        for r,u in possible:
            dest=diagram(i+1,u,ones+(r==0),fives+(r==4))
            if dest>=0: nxt.append((r,dest))
        if not nxt: return -1
        key=tuple(nxt)
        if key not in layers[i]:
            layers[i][key]=len(outs[i])
            outs[i].append(key)
        return layers[i][key]
    assert diagram(0,root,0,0)==0
    tight=-D[v][5]
    now=[tight]
    for i in range(25):
        u=(v+1+i)%n
        lab=[*R[v,u],no,X[v,u]]
        nxt=[new() for _ in outs[i+1]] if i<24 else [tight]
        incoming=[[] for _ in nxt]
        support=[[] for _ in lab]
        for z,edges in zip(now,outs[i]):
            arcs=[]
            for r,k in edges:
                a=new()
                F.extend([[-a,z],[-a,lab[r]],[-a,nxt[k]]])
                arcs.append(a)
                incoming[k].append(a)
                support[r].append(a)
            F.append([-z,*arcs])
        for z,arcs in zip(nxt,incoming): F.append([-z,*arcs])
        for r in (0,1,2,3,4,6): F.append([-tight,-lab[r],*support[r]])
        now=nxt
    diagram.cache_clear()

first,last,mid={},{},{}
slots=[]
for j in range(1,n):
    col=[X[i,j] for i in range(j)]
    slots.extend(total(col,2))
    for i,x in enumerate(col):
        lo,hi=OR(col[:i]),OR(col[i+1:])
        first[i,j]=-OR([-x,lo])
        last[i,j]=-OR([-x,hi])
        mid[i,j]=-OR([-x,-lo,-hi])
for a,b,c,d in combinations(V,4):
    q=[-X[a,b],-X[a,c],-X[a,d],-X[b,c],-X[b,d],-X[c,d]]
    F.extend([q+[first[a,d]],q+[last[b,c]]])
for i in range(1,24):
    z=total([mid[i,j] for j in range(i+2,n)],2)
    slots.append(z[0])
    if len(z)>1: F.append([-z[1]])
assert len(slots)==72
missing=total([-x for x in slots],8)
excess=total([q for d in D for q in d[5:19]],15)
high=total([d[5] for d in D],15)

hint25={(i,j) for i,j in pairs if j<25 and j-i<=3}
hint25.update((i-1,j-1) for i,j in [(1,5),(1,24),(2,24),(2,25)])
hint25.difference_update((i-1,j-1) for i,j in [(2,4),(2,5),(21,24),(22,24)])
hint=[X[i,j] if (i,j) in hint25 or (j==25 and j-i<=3) else -X[i,j] for i,j in pairs]

def recount(model,m):
    pos=set(model)
    blue={(i,j) for i,j in pairs if X[i,j] in pos}
    mc=ap=n7=n5=0
    for s in combinations(V,7):
        n7+=1
        mc+=((s[0],s[-1]) not in blue and all(x not in blue for x in zip(s,s[1:])))
    for a,b,c,d,e in combinations(V,5):
        n5+=1
        ap+=all(x in blue for x in ((a,e),(b,e),(b,d),(c,d)))
    assert (len(blue),mc,n7,ap,n5)==(m,0,657800,0,65780)
    print("BLUE 1-based:",sorted((i+1,j+1) for i,j in blue),
          "certificate:",(m,mc,n7,ap,n5),flush=True)

def check(units,proof,stop):
    added=0
    with Solver(name="m22",bootstrap_with=F) as S:
        for x in units: S.add_clause([x])
        for line in proof+["0"]:
            if line.startswith("d"): continue
            q=list(map(int,line.split()))
            assert q.pop()==0
            ok,_=S.propagate(assumptions=[-x for x in q])
            if ok: return "failed RUP",added+1
            added+=1
            if not q: return "checked to empty",added
            S.add_clause(q)
            if added%1000==0 and monotonic()>stop: return "incomplete RUP",added

print("base vars/clauses",nv,len(F),"setup seconds",round(monotonic()-start,2),flush=True)
for m,budget in [(69,55),(72,45),(70,55),(71,45)]:
    if deadline-monotonic()<7: break
    e=2*m-130
    units=exact(missing,72-m)+exact(excess,e)+[-high[e]]+[-d[5+e] for d in D]
    if m==72: units+=slots
    with Solver(name="g4",bootstrap_with=F,with_proof=True) as S:
        for x in units: S.add_clause([x])
        S.set_phases(hint)
        timer=Timer(max(1,min(budget,deadline-monotonic()-3)),S.interrupt)
        timer.start()
        try:
            ans=S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("m",m,"status",ans,"conflicts",S.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            recount(S.get_model(),m)
            break
        proof=S.get_proof() if ans is False else None
    if proof is not None:
        digest=sha256(("\n".join(proof)+"\n").encode()).hexdigest()
        result=check(units,proof,min(deadline,monotonic()+130))
        print("m",m,"proof",digest,result,flush=True)
        del proof
```

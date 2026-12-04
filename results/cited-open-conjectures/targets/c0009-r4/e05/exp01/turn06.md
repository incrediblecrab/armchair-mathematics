```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from threading import Timer
from time import monotonic
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Finish the difficult full-Y cuts using short red clauses and a cyclic
# midpoint encoding of C5. Neither optimization fixes a compatible edge.
clock=monotonic()
N=40
V=tuple(range(N))
P=tuple(combinations(V,2))
alt=(0,9,1,8,2,7,3,6,4,5)
perms=(alt,tuple(9-i for i in alt))
profiles=[x for x in product(range(7,10),repeat=3) if sum(x)>=25]

def pack(bits):
    return int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),"little")

def nobad(order,tab,full):
    n=len(order)
    E=[[tab[x][y] for x,y in zip(order,order[g:])] for g in range(n)]
    F=G=[[full]*(n-g) for g in range(n)]
    for t in range(2,11):
        A,B=[None]*n,[None]*n
        A[t-2]=B[t-2]=[0]*(n-t+2)
        for g in range(t-1,n):
            A[g]=[a|(e&b) for a,e,b in zip(A[g-1],E[g],G[g-1][1:])]
            B[g]=[b|(e&a) for b,e,a in zip(B[g-1][1:],E[g],F[g-1])]
        F,G=A,B
    bad=0
    for g in range(9,n): bad|=F[g][-1]|G[g][0]
    return full^bad

def wgen(u):
    c=15;q=c-u
    for h in range(4):
        m=c-h
        masks=[]
        for x in range(1,1<<m,2):
            s=x.bit_count()
            if max(s,m-s)+h>9: continue
            n=k=0
            for i in range(m):
                if x>>i&1: n+=1
                elif n: k+=1;n-=1
            if k>=6: masks.append(x)
        arr=np.array(masks,dtype=np.uint32); full=(1<<len(arr))-1
        src=[pack(arr>>i&1) for i in range(m)]
        tab=[[full]*(m+1) for _ in range(m+1)]
        for i,j in combinations(range(m),2):
            tab[i][j]=tab[j][i]=full^(src[i]&~src[j])
        for holes in combinations(range(c),h):
            hole=set(holes); it=iter(range(m))
            rank=[m if i in hole else next(it) for i in range(c)]
            good=nobad(rank[q:]+rank[:q],tab,full)
            while good:
                bit=good&-good; x=masks[bit.bit_length()-1]; good-=bit
                yield ''.join('Z' if i==m else 'S' if x>>i&1 else 'T' for i in rank)

@lru_cache(None)
def bank(side,s,t,h,d):
    k=d-16
    base=(s+h,t,1) if side==0 else (1,s,t+h)
    words=[]
    for p in profiles:
        if sum(p)!=d: continue
        a,b,c=(x-y for x,y in zip(p,base))
        if min(a,b,c)<0 or (side and h and b==0): continue
        for ones in combinations(range(k),a):
            one=set(ones)
            for twos in combinations([i for i in range(k) if i not in one],b):
                two=set(twos)
                word=tuple(1 if i in one else 2 if i in two else 3 for i in range(k))
                if side:
                    mx=0
                    for r in word:
                        if r>mx+1: break
                        mx=max(mx,r)
                    else: words.append(word)
                else: words.append(word)
    if not words: return
    arr=np.array(words,dtype=np.uint8); full=(1<<len(words))-1
    same={(i,j):pack(arr[:,i]>=arr[:,j]) for i,j in combinations(range(k),2)}
    cross={(z,j):pack(arr[:,j]>=rb if side else arr[:,j]<=ra)
           for z,ra,rb in [('S',1,2),('T',2,3),('Z',1,3)] for j in range(k)}
    return words,full,same,cross

def sidewords(u,w,side):
    s,t,h=map(w.count,'STZ'); q=15-u; out=[]
    for d in (25,26,27):
        banked=bank(side,s,t,h,d)
        if not banked: continue
        words,full,same,cross=banked
        k=d-16; partner=d-1
        tab=[[0]*d for _ in range(d)]
        for i,j in combinations(range(15),2):
            if w[i]+w[j]!='ST': tab[i][j]=tab[j][i]=full
        for (i,j),x in same.items(): tab[15+i][15+j]=tab[15+j][15+i]=x
        for j in range(k):
            tab[15+j][partner]=tab[partner][15+j]=full
            for i,z in enumerate(w): tab[i][15+j]=tab[15+j][i]=cross[z,j]
        H=tuple(range(15,15+k))
        mid=H+(partner,) if side else (partner,)+H
        good=nobad(tuple(range(q,15))+mid+tuple(range(q)),tab,full)
        while good:
            bit=good&-good; good-=bit;out.append(words[bit.bit_length()-1])
    return tuple(out)

def cert(rows):
    def blue(i,j): return rows[i]>>j&1
    @lru_cache(None)
    def red(i,j,t,r):
        if j-i+1<t or blue(i,j): return 0
        if t==2: return 1
        if r: return sum(red(i,k,t-1,0) for k in range(i+1,j))
        return sum(red(k,j,t-1,1) for k in range(i+1,j))
    return tuple(sum(red(i,j,10,r) for i,j in P) for r in (0,1))+(
        sum(blue(i,j)&blue(j,k)&blue(k,l)&blue(l,m)&blue(i,m)
            for i,j,k,l,m in combinations(V,5)),)

# Shared base is independent of the W word. D(i,j) means that the open
# clockwise arc i..j supports a blue two-edge path from i to j.
# Two consecutive such paths and a blue closing edge are exactly a C5.
def base():
    p=IDPool()
    E=[[0]*N for _ in V];f=[]
    for i,j in P: E[i][j]=E[j][i]=p.id()
    D={}
    for i in V:
        for gap in range(2,N-1):
            j=(i+gap)%N
            d=p.id();D[i,j]=d
            for t in range(1,gap):
                k=(i+t)%N
                f.append([-E[i][k],-E[k][j],d])
    for (i,k),d in D.items():
        for gap in range(2,(i-k)%N):
            j=(k+gap)%N
            f.append([-d,-D[k,j],-E[j][i]])
    prev={}
    for t in range(2,11):
        cur={}
        for g in range(t-1,N):
            for i in range(N-g):
                j=i+g
                for r in (0,1):
                    cl=[E[i][j]]
                    if t>2: cl.append(-prev[(i,j-1,0) if r else (i+1,j,1)])
                    if t<10:
                        x=p.id();cur[i,j,r]=x;cl.append(x)
                        if g>=t:
                            sub=(i+1,j,r) if r else (i,j-1,r)
                            f.append([-cur[sub],x])
                    f.append(cl)
        prev=cur
    for z in V:
        f.extend(CardEnc.atmost([E[z][j] for j in V if j!=z],bound=27,vpool=p,
                                encoding=EncType.seqcounter).clauses)
    return p.top,E,f

top,E,baseclauses=base()

def formula(u,w,aw,bw):
    a=u+24;b=u
    W=tuple(range(a+1,N))+tuple(range(b)); H=tuple(range(b+1,a))
    p=IDPool(start_from=top+1); f=[]
    yes=p.id();f.append([yes])
    known={E[a][b]:True}
    for z in W:
        known[E[z][a]]=known[E[z][b]]=True
    for i,j in combinations(range(15),2):
        if w[i]+w[j]!='ST': known[E[W[i]][W[j]]]=False
    f.extend([x if val else -x] for x,val in known.items())
    def amo(xs):
        if len(xs)<8: f.extend([-x,-y] for x,y in combinations(xs,2))
        else:
            f.extend(CardEnc.atmost(xs,bound=1,vpool=p,encoding=EncType.seqcounter).clauses)
    def one(xs):
        f.append(xs);amo(xs)
    for z in H: f.append([-E[a][z],-E[b][z]])
    for i,j in combinations(H,2): f.append([-E[b][i],-E[a][j],-E[i][j]])

    inc=[[] for _ in W]; hits=[]
    for i,z in enumerate(W):
        out=[]
        for j in range(i+1,15):
            if w[i]+w[j]!='ST': continue
            m=p.id();f.append([-m,E[z][W[j]]]);out.append(m)
            inc[i].append(m);inc[j].append(m)
        if out:
            h=p.id();f.append([-h]+out);hits.append(h)
    for ms in inc: amo(ms)
    f.extend(CardEnc.atleast(hits,bound=6,vpool=p,encoding=EncType.seqcounter).clauses)

    for side,(words,anchor,partner) in enumerate(((aw,a,b),(bw,b,a))):
        # A trie reads the exclusive-neighbor word, skipping nonmembers.
        # Each step actually consumes its selected edge color and level.
        prefixes={()}
        for word in words: prefixes.update(word[:i] for i in range(1,len(word)+1))
        M=max(map(len,words)); m=min(map(len,words))
        old={():yes}
        ranks={partner:{1 if side else 3:yes}}
        for i,z in enumerate(W):
            r=(2 if w[i]=='S' else 3) if side else (2 if w[i]=='T' else 1)
            ranks[z]={r:yes}
        for j,z in enumerate(H):
            member=E[anchor][z]
            rr={r:p.id() for r in (1,2,3)}
            ranks[z]=rr
            f.append([-member]+list(rr.values()))
            f.extend([-x,member] for x in rr.values());amo(list(rr.values()))
            nxt={s:p.id() for s in prefixes if max(0,m-len(H)+j+1)<=len(s)<=j+1}
            # Forward implications suffice: exactly one letter or a skip.
            for s,x in old.items():
                f.append([-x,member]+([nxt[s]] if s in nxt else []))
                for r,y in rr.items():
                    k=s+(r,)
                    f.append([-x,-y]+([nxt[k]] if k in nxt else []))
            old=nxt
        for s,x in old.items():
            if s not in words: f.append([-x])
        order=tuple(range(anchor+1,N))+tuple(range(anchor))
        for j,z in enumerate(order):
            for r,rz in ranks[z].items():
                sup=[]
                for x in order[:j]:
                    edge=E[x][z]
                    for k,rx in ranks[x].items():
                        if k>=r: f.append([-rz,-rx,-edge])
                        if k==r-1:
                            if rx==yes: sup.append(edge)
                            else:
                                y=p.id();f.extend(([-y,rx],[-y,edge]));sup.append(y)
                if r>1: f.append([-rz]+sup)

    # Every forced independent set in the S->T compatibility graph lies
    # in {early T} U {late S} U Z for a suitable split. For every red
    # eight- or nine-subclique materialize the paper's two path clauses
    # with respectively two or one arbitrary vertices added. Red internal
    # edges disappear, producing short clauses with no auxiliary gates.
    clqs=set()
    for cut in range(16):
        K=tuple(z for j,z in enumerate(W)
                if w[j]=='Z' or (w[j]=='T' and j<cut) or (w[j]=='S' and j>=cut))
        for k in (8,9): clqs.update(tuple(sorted(t)) for t in combinations(K,k))
    short=set()
    for K in clqs:
        rest=set(V)-set(K)
        for extra in combinations(sorted(rest),10-len(K)):
            t=sorted(K+extra)
            for perm in perms:
                edges=[E[t[i]][t[j]] for i,j in zip(perm,perm[1:])
                       if t[i] in extra or t[j] in extra]
                if not any(known.get(x) is True for x in edges):
                    short.add(tuple(sorted(x for x in edges if x not in known)))
    f.extend(short)
    return f

def run(u,row,seconds):
    w,A,B=row
    f=formula(u,w,A,B)
    with Glucose4(bootstrap_with=baseclauses) as solver:
        solver.append_formula(f)
        timer=Timer(seconds,solver.interrupt);timer.daemon=True;timer.start()
        try: ans=solver.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join()
        if ans is True:
            pos=set(solver.get_model());rows=[0]*N
            for i,j in P:
                if E[i][j] in pos: rows[i]|=1<<j;rows[j]|=1<<i
            counts=cert(rows)
            print('FULL 40-VERTEX BLUE ROW MASKS',list(map(hex,rows)),
                  '(I,R,C)',counts,'u,w',u,w,flush=True)
            assert counts==(0,0,0)
        return ans

left7=['SSSSSSTSTTTTTTT','SSSSSTSSTTTTTTT','SSSSTSSSTTTTTTT','SSSTSSSSTTTTTTT',
       'SSSSSSZSTTTTTTT','SSSSTSSSTZTTTTT','SSSSZSSSTTTTTTT','SSSTSSSSTTTZTTT',
       'SSSTSSSSTTZTTTT','SSSTSSSSTZTTTTT']
domains={}
for u,ws in ((7,left7),(6,wgen(6))):
    rows=[]
    for w in ws:
        A=sidewords(u,w,0)
        if A:
            B=sidewords(u,w,1)
            if B: rows.append((w,A,B))
    assert len(rows)==(10 if u==7 else 94)
    domains[u]=sorted(rows,key=lambda t:(len(t[1])*len(t[2]),t[0]))
print('prepared domains',[(u,len(row)) for u,row in domains.items()],
      'seconds',round(monotonic()-clock,1),flush=True)
excluded={6:set(),7:set()}
found=False
for budget in (0.9,3.0,12.0):
    for u in (7,6):
        for row in domains[u]:
            if monotonic()-clock>275 or found: break
            if row[0] in excluded[u]: continue
            ans=run(u,row,min(budget,max(.1,278-(monotonic()-clock))))
            if ans is True: found=True;break
            if ans is False: excluded[u].add(row[0])
        left=[row[0] for row in domains[u] if row[0] not in excluded[u]]
        print('budget',budget,'u',u,'UNSAT of this domain',len(excluded[u]),
              'left',len(left),left if len(left)<=20 else dict(Counter(x.count('Z') for x in left)),
              'elapsed',round(monotonic()-clock,1),flush=True)
    if found or monotonic()-clock>275 or all(len(excluded[u])==len(domains[u]) for u in domains):
        break
```

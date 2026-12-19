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

# All interior full-Y placements at c=15, up to reflection of the entire
# linear order: (u,v)=(u,u+24) reflects to the branch indexed by 15-u.
# Unlike fixing a single pair of exclusive-neighbor words, each SAT table
# contains every surviving word, allows arbitrary interleaving, and leaves
# every rank-compatible edge optional except for logically necessary clauses.
N, c = 40, 15
V = tuple(range(N))
P = tuple(combinations(V,2))
profiles = tuple(p for p in product(range(7,10),repeat=3) if sum(p)>=25)
clock = monotonic()

def packed(bits):
    return int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),"little")

def forced(order,tab,full):
    n=len(order)
    edges=[[tab[x][y] for x,y in zip(order,order[g:])] for g in range(n)]
    F=G=[[full]*(n-g) for g in range(n)]
    for t in range(2,11):
        A,B=[None]*n,[None]*n
        A[t-2]=B[t-2]=[0]*(n-t+2)
        for g in range(t-1,n):
            A[g]=[a|(e&b) for a,e,b in zip(A[g-1],edges[g],G[g-1][1:])]
            B[g]=[b|(e&a) for b,e,a in zip(B[g-1][1:],edges[g],F[g-1])]
        F,G=A,B
    bad=0
    for g in range(9,n):
        bad |= F[g][-1] | G[g][0]
    return bad

def common_words(u):
    q=c-u
    for h in range(19-c):
        m=c-h
        masks=[]
        for mask in range(1,1<<m,2):
            s=mask.bit_count()
            if max(s,m-s)+h>9: continue
            free=matched=0
            for i in range(m):
                if mask>>i&1: free+=1
                elif free: free-=1; matched+=1
            if matched>=c-9: masks.append(mask)
        arr=np.array(masks,dtype=np.uint32)
        full=(1<<len(masks))-1
        src=[packed((arr>>i)&1) for i in range(m)]
        tab=[[full]*(m+1) for _ in range(m+1)]
        for i,j in combinations(range(m),2):
            tab[i][j]=tab[j][i]=full^(src[i]&~src[j])
        for holes in combinations(range(c),h):
            hole=set(holes)
            it=iter(range(m))
            rank=[m if i in hole else next(it) for i in range(c)]
            good=full^forced(rank[q:]+rank[:q],tab,full)
            while good:
                bit=good&-good
                mask=masks[bit.bit_length()-1]
                yield ''.join('Z' if i==m else 'S' if mask>>i&1 else 'T' for i in rank)
                good-=bit

@lru_cache(None)
def bank(side,s,t,h,d):
    base=(s+h,t,1) if side==0 else (1,s,t+h)
    size=d-1-c
    words=[]
    for prof in profiles:
        if sum(prof)!=d: continue
        k=tuple(x-y for x,y in zip(prof,base))
        if min(k)<0 or (side==1 and h and not k[1]): continue
        for ones in combinations(range(size),k[0]):
            one=set(ones)
            for twos in combinations([i for i in range(size) if i not in one],k[1]):
                two=set(twos)
                word=tuple(1 if i in one else 2 if i in two else 3 for i in range(size))
                if side==1:
                    mx=0
                    for r in word:
                        if r>mx+1: break
                        mx=max(mx,r)
                    else: words.append(word)
                else: words.append(word)
    if not words: return None
    arr=np.array(words,dtype=np.uint8)
    full=(1<<len(words))-1
    same={(i,j):packed(arr[:,i]>=arr[:,j]) for i,j in combinations(range(size),2)}
    cross={}
    for z,ra,rb in [('S',1,2),('T',2,3),('Z',1,3)]:
        for i in range(size):
            cross[z,i]=packed(arr[:,i]<=ra if side==0 else arr[:,i]>=rb)
    return words,full,same,cross

def sidewords(w,u,side):
    s,t,h=map(w.count,'STZ')
    q=c-u
    out=[]
    for d in (25,26,27):
        codes=bank(side,s,t,h,d)
        if codes is None: continue
        words,full,same,cross=codes
        size=d-1-c
        partner=d-1
        tab=[[0]*d for _ in range(d)]
        for i,j in combinations(range(c),2):
            if w[i]+w[j]!='ST': tab[i][j]=tab[j][i]=full
        for (i,j),m in same.items(): tab[c+i][c+j]=tab[c+j][c+i]=m
        for j in range(size):
            tab[c+j][partner]=tab[partner][c+j]=full
            for i,z in enumerate(w): tab[i][c+j]=tab[c+j][i]=cross[z,j]
        H=tuple(range(c,c+size))
        mid=(partner,)+H if side==0 else H+(partner,)
        good=full^forced(tuple(range(q,c))+mid+tuple(range(q)),tab,full)
        while good:
            bit=good&-good
            out.append(words[bit.bit_length()-1])
            good-=bit
    return tuple(out)

def domain(u):
    result=[]
    for w in common_words(u):
        A=sidewords(w,u,0)
        if A:
            B=sidewords(w,u,1)
            if B: result.append((w,A,B))
    return sorted(result)

def build(u,dom):
    p=IDPool()
    f=[]
    E={ij:p.id(('e',)+ij) for ij in P}
    def e(i,j): return E[min(i,j),max(i,j)]
    def atmost(xs,k):
        if len(xs)>k:
            f.extend(CardEnc.atmost(xs,bound=k,vpool=p,encoding=EncType.seqcounter).clauses)
    def atleast(xs,k):
        f.extend(CardEnc.atleast(xs,bound=k,vpool=p,encoding=EncType.seqcounter).clauses)
    def one(xs):
        f.append(xs)
        if len(xs)<10: f.extend([-x,-y] for x,y in combinations(xs,2))
        else: atmost(xs,1)
    b=u; a=u+24
    W=tuple(range(a+1,N))+tuple(range(b))
    H=tuple(range(b+1,a))
    assert len(W)==c and len(H)==23
    true=p.id('true')
    f.extend(([true],[e(a,b)]))
    for z in W: f.extend(([e(a,z)],[e(b,z)]))
    for z in H: f.append([-e(a,z),-e(b,z)])

    S=[p.id(('S',z)) for z in W]
    T=[p.id(('T',z)) for z in W]
    choice={w:p.id(('W',w)) for w,A,B in dom}
    f.append(list(choice.values()))
    alt=(0,9,1,8,2,7,3,6,4,5)
    clique_rules={}
    for w,A,B in dom:
        d=choice[w]
        for j,z in enumerate(w):
            f.append([-d,S[j] if z=='S' else -S[j]])
            f.append([-d,T[j] if z=='T' else -T[j]])
        for excluded in 'ST':
            K=frozenset(W[i] for i,x in enumerate(w) if x!=excluded)
            if len(K)!=9: continue
            if K not in clique_rules:
                gate=p.id(('K9',tuple(sorted(K))))
                clique_rules[K]=gate
                for z in set(V)-K:
                    t=sorted(K|{z})
                    for perm in (alt,tuple(9-i for i in alt)):
                        path=[t[k] for k in perm]
                        f.append([-gate]+[e(i,j) for i,j in zip(path,path[1:]) if z in (i,j)])
            f.append([-d,clique_rules[K]])

    for side,(anchor,partner) in enumerate(((a,b),(b,a))):
        words=sorted(set(word for row in dom for word in row[1+side]))
        wc={w:p.id(('word',side,w)) for w in words}
        # Equal lists of admissible side words share a gate.
        classes={}
        for row in dom:
            ws=row[1+side]
            if ws not in classes:
                y=p.id(('list',side,len(classes)))
                classes[ws]=y
                f.append([-y]+[wc[w] for w in ws])
            f.append([-choice[row[0]],classes[ws]])
        M=max(map(len,words)); m=min(map(len,words))
        slot={}
        for j in range(M):
            vals=sorted(set(w[j] if j<len(w) else 0 for w in words))
            for r in vals: slot[j,r]=p.id(('slot',side,j,r))
            one([slot[j,r] for r in vals])
        for w,y in wc.items():
            f.extend([-y,slot[j,w[j] if j<len(w) else 0]] for j in range(M))

        ranks={partner:{3 if side==0 else 1:true}}
        for j,z in enumerate(W):
            ranks[z]={1:-T[j],2:T[j]} if side==0 else {2:S[j],3:-S[j]}
        old={0:true}
        for i,z in enumerate(H):
            member=e(anchor,z)
            rr={r:p.id(('rank',anchor,z,r)) for r in (1,2,3)}
            ranks[z]=rr
            f.append([-member]+list(rr.values()))
            f.extend([-x,member] for x in rr.values())
            f.extend([-x,-y] for x,y in combinations(rr.values(),2))
            nxt={k:p.id(('count',side,i+1,k))
                 for k in range(max(0,m-len(H)+i+1),min(M,i+1)+1)}
            one(list(nxt.values()))
            for k,st in old.items():
                f.append([-st,member]+([nxt[k]] if k in nxt else []))
                f.append([-st,-member]+([nxt[k+1]] if k+1 in nxt else []))
                if (k,0) in slot: f.append([-st,-member,-slot[k,0]])
                for r in (1,2,3):
                    if (k,r) in slot: f.append([-st,-member,-slot[k,r],rr[r]])
            old=nxt
        for w,y in wc.items(): f.append([-y,old[len(w)]])

        # Canonical longest-path ranks, including a real predecessor for
        # every level 2 or 3. The ranks refer to CYCLIC anchor order only.
        order=tuple(range(anchor+1,N))+tuple(range(anchor))
        for j,z in enumerate(order):
            for r,rz in ranks[z].items():
                support=[]
                for x in order[:j]:
                    edge=e(x,z)
                    for k,rx in ranks[x].items():
                        if k>=r: f.append([-rz,-rx,-edge])
                        if k==r-1:
                            y=p.id(('pred',anchor,x,z,k))
                            f.extend(([-y,rx],[-y,edge]))
                            support.append(y)
                if r>1: f.append([-rz]+support)

    for i,j in combinations(H,2): f.append([-e(b,i),-e(a,j),-e(i,j)])
    match=[[] for _ in W]; out=[[] for _ in W]
    for i,j in combinations(range(c),2):
        x=e(W[i],W[j])
        f.extend(([-x,S[i]],[-x,T[j]]))
        y=p.id(('match',i,j))
        f.append([-y,x])
        match[i].append(y); match[j].append(y); out[i].append(y)
    hits=[]
    for i in range(c):
        atmost(match[i],1)
        h=p.id(('hit',i))
        f.append([-h]+out[i]); hits.append(h)
    atleast(hits,c-9)

    prev={}
    for t in range(2,11):
        cur={}
        for g in range(t-1,N):
            for i in range(N-g):
                j=i+g
                for r in (0,1):
                    cl=[e(i,j)]
                    if t>2: cl.append(-prev[(i,j-1,0) if r else (i+1,j,1)])
                    if t<10:
                        x=p.id(('red',t,i,j,r)); cur[i,j,r]=x; cl.append(x)
                        if g>=t:
                            sub=(i+1,j,r) if r else (i,j-1,r)
                            f.append([-cur[sub],x])
                    f.append(cl)
        prev=cur
    prev=E
    for t in (2,3,4):
        cur={}
        for i,j in P:
            if j-i<t: continue
            y=-e(i,j) if t==4 else p.id(('blue',t,i,j))
            cur[i,j]=y
            for k in range(i+t-1,j): f.append([-prev[i,k],-e(k,j),y])
        prev=cur
    for z in V: atmost([e(z,j) for j in V if j!=z],27)
    return p,f,E,choice

def certificate(rows):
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

def search(u,dom,deadline):
    p,f,E,choice=build(u,dom)
    excluded=set()
    with Glucose4(bootstrap_with=f) as solver:
        def attempt(ws,seconds):
            if len(ws)==len(dom): assumptions=[]
            elif len(ws)==1: assumptions=[choice[ws[0]]]
            else:
                y=p.id()
                solver.add_clause([-y]+[choice[w] for w in ws])
                assumptions=[y]
            timer=Timer(seconds,solver.interrupt)
            timer.daemon=True
            timer.start()
            try: ans=solver.solve_limited(assumptions=assumptions,expect_interrupt=True)
            finally: timer.cancel(); timer.join(); solver.clear_interrupt()
            if ans is True:
                positive=set(solver.get_model())
                rows=[0]*N
                for (i,j),x in E.items():
                    if x in positive: rows[i]|=1<<j; rows[j]|=1<<i
                cert=certificate(rows)
                print("FULL 40-VERTEX BLUE ROW MASKS",list(map(hex,rows)),
                      "(I,R,C)",cert,flush=True)
                assert cert==(0,0,0)
                return True
            if ans is False:
                excluded.update(ws)
                for w in ws: solver.add_clause([-choice[w]])
            return ans
        order=sorted(choice,key=lambda w:(w.count('Z'),w.count('S'),w))
        ans=attempt(order,2.0)
        if ans is True: return True
        if ans is None:
            for width,seconds in ((12,0.9),(3,0.45),(1,0.7),(1,2.0)):
                remain=[w for w in order if w not in excluded]
                for i in range(0,len(remain),width):
                    if monotonic()>=deadline: break
                    if attempt(remain[i:i+width],seconds) is True: return True
                if monotonic()>=deadline or len(excluded)==len(order): break
    left=[w for w in order if w not in excluded]
    print("u",u,"reflected u",c-u,"domain",len(dom),"UNSAT words",len(excluded),
          "unresolved",len(left),"unresolved by Z",dict(Counter(w.count('Z') for w in left)),
          "unresolved words" if len(left)<=20 else "first unresolved",
          left if len(left)<=20 else left[:3],"elapsed",round(monotonic()-clock,1),flush=True)
    return False

expected={1:193,2:69,3:85,4:30,5:130,6:94,7:144}
for u in (4,3,2,6,5,7,1):
    if monotonic()-clock>249: break
    dom=domain(u)
    assert len(dom)==expected[u],(u,len(dom))
    print("testing u",u,"distinct exclusive-word lists",
          [len({row[i] for row in dom}) for i in (1,2)],
          "distinct exclusive words",
          [len({x for row in dom for x in row[i]}) for i in (1,2)],flush=True)
    if search(u,dom,min(clock+277,monotonic()+31)): break
```

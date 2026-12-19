```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from threading import Timer
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Full Y, (u,v)=(4,28), c=15. Turn 3 reduced this branch to 30 words,
# no Z, both degrees 25. The 18 exclusive neighbors lie in the middle.
# Additional forced red edges: B-only before A-only in that middle.
# Otherwise a,w,b,B,A,a is a cyclically increasing blue C5 for any w in W.
start = monotonic()
c, u, q = 15, 4, 11
profiles = [p for p in product(range(7,10), repeat=3) if sum(p)==25]

def pack(bits):
    return int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),"little")

def forced(order,tab,full):
    n=len(order)
    edge=[[tab[x][y] for x,y in zip(order,order[g:])] for g in range(n)]
    F=G=[[full]*(n-g) for g in range(n)]
    for t in range(2,11):
        A,B=[None]*n,[None]*n
        A[t-2]=B[t-2]=[0]*(n-t+2)
        for g in range(t-1,n):
            A[g]=[a|(e&b) for a,e,b in zip(A[g-1],edge[g],G[g-1][1:])]
            B[g]=[b|(e&a) for b,e,a in zip(B[g-1][1:],edge[g],F[g-1])]
        F,G=A,B
    bad=0
    for g in range(9,n):
        bad |= F[g][-1] | G[g][0]
    return bad

def common_words():
    masks=[]
    for mask in range(1,1<<c,2):
        if not 6<=mask.bit_count()<=9: continue
        free=matched=0
        for i in range(c):
            if mask>>i&1: free+=1
            elif free: matched+=1; free-=1
        if matched>=6: masks.append(mask)
    arr=np.array(masks,dtype=np.uint32)
    full=(1<<len(masks))-1
    src=[pack((arr>>i)&1) for i in range(c)]
    tab=[[full]*c for _ in range(c)]
    for i,j in combinations(range(c),2):
        tab[i][j]=tab[j][i]=full^(src[i]&~src[j])
    good=full^forced(tuple(range(q,c))+tuple(range(q)),tab,full)
    while good:
        bit=good&-good
        mask=masks[bit.bit_length()-1]
        yield ''.join('S' if mask>>i&1 else 'T' for i in range(c))
        good-=bit

@lru_cache(None)
def wordbank(side,s):
    t=c-s
    base=(s,t,1) if side=='A' else (1,s,t)
    words=[]
    for prof in profiles:
        k=tuple(x-y for x,y in zip(prof,base))
        if min(k)<0: continue
        for ones in combinations(range(9),k[0]):
            one=set(ones)
            for twos in combinations([j for j in range(9) if j not in one],k[1]):
                two=set(twos)
                word=tuple(1 if j in one else 2 if j in two else 3 for j in range(9))
                if side=='B':
                    mx=0
                    for r in word:
                        if r>mx+1: break
                        mx=max(mx,r)
                    else: words.append(word)
                else: words.append(word)
    if not words: return None
    arr=np.array(words,dtype=np.uint8)
    full=(1<<len(words))-1
    same={(i,j):pack(arr[:,i]>=arr[:,j]) for i,j in combinations(range(9),2)}
    cross={}
    for z in 'ST':
        r={'A':{'S':1,'T':2},'B':{'S':2,'T':3}}[side][z]
        for j in range(9):
            cross[z,j]=pack(arr[:,j]<=r if side=='A' else arr[:,j]>=r)
    return words,full,same,cross

def side_words(w,side):
    bank=wordbank(side,w.count('S'))
    if bank is None: return []
    words,full,same,cross=bank
    tab=[[0]*25 for _ in range(25)]
    for i,j in combinations(range(c),2):
        if w[i]+w[j]!='ST': tab[i][j]=tab[j][i]=full
    for (i,j),m in same.items(): tab[c+i][c+j]=tab[c+j][c+i]=m
    for i,z in enumerate(w):
        for j in range(9): tab[i][c+j]=tab[c+j][i]=cross[z,j]
    for j in range(9): tab[24][c+j]=tab[c+j][24]=full
    H=tuple(range(15,24))
    middle=(24,)+H if side=='A' else H+(24,)
    good=full^forced(tuple(range(q,c))+middle+tuple(range(q)),tab,full)
    out=[]
    while good:
        bit=good&-good
        out.append(words[bit.bit_length()-1])
        good-=bit
    return out

cases=[]
for w in common_words():
    A,B=side_words(w,'A'),side_words(w,'B')
    if A and B: cases.append((w,A,B))
cases.sort(key=lambda t:(len(t[1])*len(t[2]),t[0]))
assert len(cases)==30
print('coupled branch words:',len(cases),'side-word pair counts:',
      [len(A)*len(B) for w,A,B in cases],flush=True)

def build(w,A,B,n):
    p=IDPool()
    f=[]
    P=tuple(combinations(range(n),2))
    E={ij:p.id(('e',)+ij) for ij in P}
    def e(i,j): return E[min(i,j),max(i,j)]
    def atmost(xs,k):
        if len(xs)>k:
            f.extend(CardEnc.atmost(xs,bound=k,vpool=p,encoding=EncType.seqcounter).clauses)
    def atleast(xs,k):
        f.extend(CardEnc.atleast(xs,bound=k,vpool=p,encoding=EncType.seqcounter).clauses)
    def exactly1(xs):
        f.append(list(xs))
        if len(xs)<10: f.extend([-x,-y] for x,y in combinations(xs,2))
        else: atmost(xs,1)
    b=u
    a=n-1-q
    H=list(range(b+1,a))
    W=list(range(a+1,n))+list(range(b))
    assert len(W)==15 and len(H)==n-17
    f.append([e(a,b)])
    for z in W: f.extend(([e(a,z)],[e(b,z)]))

    # Each exclusive rank word is selected from its EXACT surviving table.
    # Place its nine letters as a subsequence of H, in conjunction with
    # the other side's placement. Remaining H positions are outside.
    rank={}
    for side,words,anchor in [('A',A,a),('B',B,b)]:
        choice=[p.id(('word',side,i)) for i in range(len(words))]
        f.append(choice)
        slot={}
        for j in range(9):
            for r in (1,2,3):
                x=p.id(('slot',side,j,r))
                slot[j,r]=x
                enabled=[v for v,word in zip(choice,words) if word[j]==r]
                f.append([-x]+enabled)
                for v in enabled: f.append([-v,x])
            exactly1([slot[j,r] for r in (1,2,3)])
        # Prefix-count state k means exactly k of this side already placed.
        states=[{0:p.id(('state',side,0,0))}]
        f.append([states[0][0]])
        for i,z in enumerate(H):
            member=e(anchor,z)
            rr=[p.id(('rank',side,z,r)) for r in (1,2,3)]
            rank[side,z]=rr
            f.append([-member]+rr)
            f.extend([-x,member] for x in rr)
            f.extend([-x,-y] for x,y in combinations(rr,2))
            nxt={k:p.id(('state',side,i+1,k))
                 for k in range(max(0,9-len(H)+i+1),min(9,i+1)+1)}
            exactly1(list(nxt.values()))
            for k,old in states[-1].items():
                f.append([-old,member]+([nxt[k]] if k in nxt else []))
                f.append([-old,-member]+([nxt[k+1]] if k+1 in nxt else []))
                if k<9:
                    for r in (1,2,3):
                        f.append([-old,-member,-slot[k,r],rr[r-1]])
            states.append(nxt)
        assert tuple(states[-1])==(9,)
    for z in H:
        f.append([-e(a,z),-e(b,z)])
        if n==35: f.append([e(a,z),e(b,z)])
    for i,j in combinations(H,2):
        f.append([-e(b,i),-e(a,j),-e(i,j)])
        for side in 'AB':
            for h in range(3):
                for k in range(h+1):
                    f.append([-rank[side,i][h],-rank[side,j][k],-e(i,j)])
    for i,z in enumerate(W):
        ra,rb=(1,2) if w[i]=='S' else (2,3)
        for x in H:
            for r in range(1,ra+1): f.append([-rank['A',x][r-1],-e(x,z)])
            for r in range(rb,4): f.append([-rank['B',x][r-1],-e(x,z)])

    incident=[[] for _ in W]
    for i,j in combinations(range(c),2):
        edge=e(W[i],W[j])
        if w[i]+w[j]!='ST':
            f.append([-edge])
        else:
            m=p.id(('match',i,j))
            f.append([-m,edge])
            incident[i].append(m); incident[j].append(m)
    hits=[]
    for i,edges in enumerate(incident):
        atmost(edges,1)
        if w[i]=='S':
            hit=p.id(('matchedS',i))
            f.append([-hit]+edges); hits.append(hit)
        else:
            f.append([e(W[i],W[k]) for k in range(i) if w[k]=='S'])
    atleast(hits,6)

    # Compact forbidden red alternating paths, in ORIGINAL linear order.
    prev={}
    for t in range(2,11):
        cur={}
        for g in range(t-1,n):
            for i in range(n-g):
                j=i+g
                for r in (0,1):
                    cl=[e(i,j)]
                    if t>2:
                        cl.append(-prev[(i,j-1,0) if r else (i+1,j,1)])
                    if t<10:
                        x=p.id(('red',t,i,j,r))
                        cur[i,j,r]=x
                        cl.append(x)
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
            end=-e(i,j) if t==4 else p.id(('blue',t,i,j))
            cur[i,j]=end
            for k in range(i+t-1,j): f.append([-prev[i,k],-e(k,j),end])
        prev=cur
    if n==40:
        for i in range(n): atmost([e(i,j) for j in range(n) if i!=j],27)
    return f,E

def counts(rows):
    n=len(rows)
    def blue(i,j): return (rows[i]>>j)&1
    @lru_cache(None)
    def red(i,j,t,r):
        if j-i+1<t or blue(i,j): return 0
        if t==2: return 1
        if r: return sum(red(i,k,t-1,0) for k in range(i+1,j))
        return sum(red(k,j,t-1,1) for k in range(i+1,j))
    return tuple(sum(red(i,j,10,r) for i,j in combinations(range(n),2)) for r in (0,1))+(
        sum(blue(i,j)&blue(j,k)&blue(k,l)&blue(l,m)&blue(i,m)
            for i,j,k,l,m in combinations(range(n),5)),)

def solve(case,n,seconds):
    f,E=build(*case,n)
    with Glucose4(bootstrap_with=f) as s:
        timer=Timer(seconds,s.interrupt)
        timer.daemon=True
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join()
        if ans is True:
            model=set(s.get_model())
            rows=[0]*n
            for (i,j),x in E.items():
                if x in model:
                    rows[i]|=1<<j; rows[j]|=1<<i
            cert=counts(rows)
            assert cert==(0,0,0),cert
            if n==40:
                print('FULL 40-VERTEX BLUE ROW MASKS',[hex(x) for x in rows],
                      '(I,R,C)',cert,flush=True)
            return 'SAT'
        return 'UNSAT' if ans is False else 'UNKNOWN'

results={}
for case in cases:
    if monotonic()-start>240: break
    w=case[0]
    ans=solve(case,35,3.3)
    results[w]=[ans]
    print(w,'35',ans,flush=True)
for case in cases:
    if monotonic()-start>258: break
    w=case[0]
    if w not in results or results[w][0]=='UNSAT': continue
    ans=solve(case,40,4.0)
    results[w].append(ans)
    print(w,'40',ans,flush=True)
    if ans=='SAT': break
print('exact disposition (35 projection, then full 40 if attempted):',
      dict(Counter(tuple(v) for v in results.values())),
      'unvisited',len(cases)-len(results),'elapsed',round(monotonic()-start,1))
```

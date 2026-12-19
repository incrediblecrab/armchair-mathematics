```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4

def branches():
    for a,b in [(8,9),(9,8),(9,9)]:
        d=a+b
        W=[]
        for aa in combinations(range(d),a):
            w=['B']*d
            for i in aa: w[i]='A'
            f=k=0
            for c in w:
                if c=='A': f+=1
                elif f: f-=1; k+=1
            if k==min(a,b): W.append(''.join(w))
        assert len(W)==4862
        M=(1<<len(W))-1
        A=[sum(1<<j for j,w in enumerate(W) if w[i]=='A') for i in range(d)]
        for t in range(11 if d==17 else 10):
            o=list(range(d-t,d))+list(range(d-t))
            e=[[M&~(A[min(i,j)]&~A[max(i,j)]) for j in o] for i in o]
            L=R=[[M]*d for i in o]
            for h in range(2,11):
                l=[[0]*d for i in o];r=[[0]*d for i in o]
                for s in range(h-1,d):
                    for i in range(d-s):
                        j=i+s
                        l[i][j]=l[i][j-1]|(e[i][j]&R[i+1][j])
                        r[i][j]=r[i+1][j]|(e[i][j]&L[i][j-1])
                L,R=l,r
            v=M
            for i in range(d): v&=~(L[i][-1]|R[0][i])
            while v:
                x=v&-v; v-=x; w=W[x.bit_length()-1]
                if d==18 and t==9 and w>w[::-1].translate(str.maketrans('AB','BA')): continue
                yield w,t

class CNF:
    def __init__(self):
        self.n=0; self.f=[]
    def new(self):
        self.n+=1; return self.n
    def add(self,*lits):
        self.f.append(list(lits))

def base(n):
    q=CNF()
    E=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2): E[i][j]=E[j][i]=q.new()
    for i,j in combinations(range(n),2):
        diag=q.new()
        for k in range(n):
            if k!=i and k!=j: q.add(-E[i][k],-E[j][k],diag if i<k<j else -diag)
    L=R=None
    for h in range(2,11):
        l={}; r={}
        for s in range(h-1,n):
            for i in range(n-s):
                j=i+s
                for D,P,prev,inner in ((l,R,(i,j-1),(i+1,j)),(r,L,(i+1,j),(i,j-1))):
                    v=[] if h==10 else [q.new()]
                    q.add(E[i][j],*([-P[inner]] if h>2 else []),*v)
                    if v:
                        D[i,j]=v[0]
                        if prev in D: q.add(-D[prev],*v)
        L,R=l,r
    return q,E

def nogood10(red):
    n=len(red)
    il=[[0]*n for i in range(n)]; ir=[[0]*n for i in range(n)]
    for s in range(1,n):
        for i in range(n-s):
            j=i+s
            il[i][j]=max(il[i+1][j],red[i][j]*(1+ir[i+1][j]))
            ir[i][j]=max(ir[i][j-1],red[i][j]*(1+il[i][j-1]))
            # il keeps the upper endpoint fixed on skips, ir the lower one.
            if max(il[i][j],ir[i][j])>=9: return True
    return False

def singleton(w,t,g,s):
    d=len(w); z=list(range(d-t,d))+[-1]+list(range(d-t))
    z.insert(g,-2)
    n=len(z); h=z.index(-1); u=z.index(-2)
    red=[[0]*n for i in z]
    for i,j in combinations(range(n),2):
        x,y=sorted((z[i],z[j]))
        if x>=0: red[i][j]=int(w[x]!='A' or w[y]!='B')
        elif x==-2:
            if y==-1: red[i][j]=1
            else:
                k=i+j-u
                red[i][j]=int((((k-h)%n<(u-h)%n))!=(s==0))
    return not nogood10(red)

def extend(q,E,w,t):
    n=len(E); d=len(w); m=n-1-d
    core=w[d-t:]+'H'+w[:d-t] if t else 'H'+w
    opts=[[s for s in [0,1] if singleton(w,t,g,s)] for g in range(d+2)]
    # Physical vertex labels: A,B,H, or O. A,B and the two outsider
    # directions carry a suffix indicating which side of H they lie on.
    labels=['A0','B0','A1','B1','H','E0','F0','E1','F1']
    tag=[{z:q.new() for z in labels} for p in range(n)]
    for v in tag:
        for i,j in combinations(v.values(),2): q.add(-i,-j)
    def bad(x,y):
        if x=='H' or y=='H':
            z=y if x=='H' else x
            return 1 if z[0] in 'AB' else -1
        # The physical first vertex is clockwise first unless only
        # the second vertex is after H.
        first,second=(y,x) if x[-1]=='0' and y[-1]=='1' else (x,y)
        f,s=first[0],second[0]
        if f in 'AB' and s in 'AB': return 0 if (f,s)==('A','B') else -1
        if (f in 'AB' and s=='F') or (f=='E' and s in 'AB'): return -1
        return 0
    # Each accepting lattice path consumes the next core vertex or
    # inserts the next outsider, preserving the original linear cut.
    state={(k,o):q.new() for k in range(d+2) for o in range(m+1)
           if d!=17 or k>t or t+o<=10}
    q.add(state[0,0])
    active=[set() for _ in range(n)]
    for (k,o),u in state.items():
        p=k+o
        if p==n: continue
        choices=[]
        def move(target,zs):
            if target not in state or not zs: return
            a=q.new(); choices.append(a)
            q.add(-a,state[target]);q.add(-a,*[tag[p][z] for z in zs])
            active[p].update(zs)
        if k<=d:
            z=core[k]
            move((k+1,o),[z if z=='H' else z+str(int(k>t))])
        if o<m:
            move((k,o+1),['EF'[s]+str(int(k>t)) for s in opts[k]])
        q.add(-u,*choices)
    rules={(x,y):bad(x,y) for x in labels for y in labels if (x,y)!=('H','H')}
    for i,j in combinations(range(n),2):
        for x in sorted(active[i]):
            for y in sorted(active[j]):
                sign=rules.get((x,y),0)
                if sign: q.add(-tag[i][x],-tag[j][y],sign*E[i][j])
    return sum(map(len,opts))

B=list(branches())
assert len(B)==1257
q,E=base(31)
base_n=q.n;base_f=len(q.f)
print('base',base_n,base_f,flush=True)
import random
rng=random.Random(3104)
for a,b in [(8,9),(9,8),(9,9)]:
    group=[(w,t) for w,t in B if w.count('A')==a and w.count('B')==b]
    for w,t in rng.sample(group,4):
        q.n=base_n;del q.f[base_f:]
        z=extend(q,E,w,t); start=monotonic()
        with Glucose4(bootstrap_with=q.f,with_proof=True) as solver:
            solver.conf_budget(3000)
            ans=solver.solve_limited()
            stats=solver.accum_stats()
            print(w,t,'types',z,'CNF',q.n,len(q.f),'answer',ans,
                  'conflicts',stats['conflicts'],'sec',round(monotonic()-start,3),
                  'proof lines',len(solver.get_proof() or []) if ans is False else '-',flush=True)
            if ans is True:
                S=set(solver.get_model())
                print('BLUE',[(i,j) for i,j in combinations(range(31),2) if E[i][j] in S],flush=True)
                raise SystemExit
```

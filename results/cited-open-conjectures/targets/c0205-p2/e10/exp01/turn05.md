```python
from itertools import combinations as C, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
import ctypes
import os
import shutil
import subprocess
import tempfile
import time

import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

start = time.monotonic()
pc = int.bit_count

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

def subs(m):
    s = m
    while True:
        yield s
        if not s:
            return
        s = (s-1) & m

def tr(F, n):
    return tuple(sum(1 << i for i,v in enumerate(F) if v >> j & 1) for j in range(n))

types = {}
for k,F,n in [('P',(3,6),3), ('B',(7,4),3), ('S',(15,),4)]:
    types[k+str(len(F))] = F,n
    types[k+str(n)] = tr(F,n),len(F)
forests = sorted((f for f in combinations_with_replacement(sorted(types),3)
                  if sum(len(types[t][0]) for t in f)==7),
                 key=lambda f:(-sum(t.startswith('P') for t in f),f))

# Pairwise common-block test. In each of the two square mixed blocks,
# fix the numbers of shared selected matched and unmatched copies for
# two rectangles. Hall's capacitated cuts test the simultaneous margins.
cpp = r'''
#include <algorithm>
#include <array>
#include <vector>
#include <unordered_map>
#include <cstring>
using namespace std;
int p(int x){return __builtin_popcount((unsigned)x);}
struct Block {
    int n, cap[256], sz[256];
    unordered_map<unsigned,int> cache;
    void init(int N,const int*g){
        n=N;cap[0]=sz[0]=0;
        for(int i=1;i<(1<<n);i++){
            cap[i]=cap[i&(i-1)]+g[__builtin_ctz((unsigned)i)];
            sz[i]=sz[i&(i-1)]+1;
        }
    }
    int overlaps(int h,int a,int b,int k,int c,int d){
        unsigned i=(h*5+a)*5+b,j=(k*5+c)*5+d;
        unsigned key=min(i,j)*6400u+max(i,j);
        auto it=cache.find(key);
        if(it!=cache.end())return it->second;
        int result=0;
        for(int m=max(0,a+c-4);m<=min(a,c);m++)
        for(int u=max(0,b+d-(n-4));u<=min(b,d);u++){
            int M[4]={4-a-c+m,a-m,c-m,m};
            int U[4]={n-4-b-d+u,b-u,d-u,u};
            bool ok=true;
            for(int x=(1<<n)-1;x>0;x--){
                int s[4]={sz[x],sz[x&~h],sz[x&~k],sz[x&~(h|k)]};
                int v=0;
                for(int l=0;l<4;l++)v+=M[l]*min(3,s[l])+U[l]*min(4,s[l]);
                if(v<cap[x]){ok=false;break;}
            }
            if(ok){
                result|=1<<m;
                if(!m&&!u)result|=32;
            }
        }
        cache[key]=result;return result;
    }
};
extern "C" void calculate(int N,const int*o,const int*E,const int*g,unsigned char*out){
    Block L,R;L.init(7,g);R.init(8,g+7);
    int maps[5][5][5][5][5]={};
    for(int t=0;t<=4;t++)for(int a=0;a+t<=4;a++){
        int T=(1<<t)-1,A=((1<<a)-1)<<t;
        for(int tt=0;tt<16;tt++)for(int aa=0;aa<16;aa++)
            if(!(tt&aa))maps[t][a][p(tt)][p(aa)][p(T&tt)]|=1<<p(A&aa);
    }
    memset(out,0,(size_t)N*N);
    for(int i=0;i<N;i++)for(int j=0;j<i;j++){
        const int*w=o+7*i,*v=o+7*j;
        int e=w[0],f=v[0];if(e==f)continue;
        bool tail=E[2*e]==E[2*f],head=E[2*e+1]==E[2*f+1];
        if((tail&&(w[2]&v[2]))||(head&&(w[1]&v[1])))continue;
        int l=L.overlaps(w[1],w[3],w[4],v[1],v[3],v[4]);
        if(tail)l=(l>>5)&1;else l&=31;
        if(!l)continue;
        int r=R.overlaps(w[2],w[5],w[6],v[2],v[5],v[6]);
        if(head)r=(r>>5)&1;else r&=31;
        while(l){
            int z=__builtin_ctz((unsigned)l);l&=l-1;
            if(maps[w[3]][w[5]][v[3]][v[5]][z]&r){
                out[(size_t)i*N+j]=out[(size_t)j*N+i]=1;break;
            }
        }
    }
}
'''
td = tempfile.TemporaryDirectory()
source = os.path.join(td.name,'pair.cpp')
libfile = os.path.join(td.name,'pair.so')
with open(source,'w') as stream:
    stream.write(cpp)
compiler = shutil.which('g++') or shutil.which('clang++')
subprocess.run([compiler,'-std=c++17','-O3','-march=native','-fPIC','-shared',
                source,'-o',libfile],check=True)
lib = ctypes.CDLL(libfile)
lib.calculate.argtypes = [ctypes.c_int]+[ctypes.c_void_p]*4
lib.calculate.restype = None

@lru_cache(None)
def profiles(i,j):
    return [(t,u,a,b) for t,u,a,b in product(range(5),range(4),range(5),range(5))
            if a+t<=4 and i+j+a+b+t+u==13
            and (not a+b or j<=5-b) and (not t+u or i<=4-u)
            and t+u<=7-i and a+b<=8-j]

@lru_cache(None)
def margin(P,Q,n):
    p=[0]; q=[0]
    for v in P: p.append(p[-1]+v)
    for v in Q: q.append(q[-1]+v)
    return {(t,u) for t in range(5) for u in range(n-3)
            if all(p[i]+q[j]<=t*min(3,j)+u*min(4,j)+(4-t)*min(3,i+j)
                   +(n-4-u)*min(4,i+j) for i in range(len(p)) for j in range(len(q)))}

def mt(g):
    return [margin(tuple(sorted((v for i,v in enumerate(g) if H>>i&1),reverse=True)),
                   tuple(sorted((v for i,v in enumerate(g) if not H>>i&1),reverse=True)),len(g))
            for H in range(1<<len(g))]

class Family:
    def __init__(self,f):
        self.f=f; F=[]; o=0
        for t in f:
            ff,n=types[t]; F.extend(x<<o for x in ff); o+=n
        self.F=tuple(F); self.G=tr(F,8)
        self.E=[(x,y) for x,v in enumerate(F) for y in bits(v)]
        self.D={p:i for i,p in enumerate(self.E)}
        H=nx.Graph()
        H.add_nodes_from((v,{'shore':v<7}) for v in range(15))
        H.add_edges_from((x,7+y) for x,y in self.E)
        self.aut=[(tuple(a[i] for i in range(7)),tuple(self.D[a[x],a[7+y]-7] for x,y in self.E))
                  for a in nx.isomorphism.GraphMatcher(H,H,node_match=lambda a,b:a==b).isomorphisms_iter()]

    def options(self,mark):
        dr=[5+(i==mark) for i in range(7)]; dc=[5]*8
        g=[d-pc(f) for d,f in zip(dr+dc,self.F+self.G)]
        left,right=mt(g[:7]),mt(g[7:])
        opts=[]; restrictions=[]
        for I in range(1,128):
            N=M=0
            for x in bits(I): M|=N&self.F[x]; N|=self.F[x]
            for y in bits(N&~M):
                x=(I&self.G[y]).bit_length()-1; e=self.D[x,y]
                for extra in subs(255^N):
                    J=(1<<y)|extra
                    NJ=0
                    for v in bits(J): NJ|=self.G[v]
                    for t,u,a,b in profiles(pc(I),pc(J)):
                        if not a+b and extra!=255^N: continue
                        if not t+u and I!=((1<<x)|(127^NJ)): continue
                        if (t,u) not in left[I] or (a,b) not in right[J]: continue
                        forbidden=0; caps=[]; bad=False
                        for H,w,ng,degs,size,low,un,rev in (
                            (I,x,self.F,dr,pc(I)+a+b,a+b,b,False),
                            (J,y,self.G,dc,pc(J)+t+u,t+u,u,True)):
                            for v in bits(H):
                                d=degs[v]-(v==w)
                                if d>size+2: bad=True; break
                                if d<size+2: continue
                                def em(c): return 1<<self.D[(c,v) if rev else (v,c)]
                                for k in bits(H&~(1<<v)&~(1<<w)):
                                    if ng[k]&~ng[v]: bad=True; break
                                    forbidden |= sum(em(c) for c in bits(ng[k]))
                                if low:
                                    C0=ng[v]&~((1<<(x if rev else y)) if v==w else 0)
                                    if pc(C0)<3+un: bad=True; break
                                    caps.append((sum(em(c) for c in bits(C0)),pc(C0)-3-un))
                        if not bad:
                            opts.append((e,I,J,t,u,a,b))
                            restrictions.append((forbidden,caps))
        return g,opts,restrictions

# At score eight the first five fully processed types from turn 3 need
# only these still-undecided orbit representatives. Absence of a marked
# row from this table is significant only for a listed forest type.
pending8={
 ('P2','P2','P3'):{0:['0159','1459','1479','1569','1589','158a','158b','159a'],
                    4:['158a','158b','159a','159b'],5:['158a','159a']},
 ('B2','P2','P3'):{0:['0259','0359','2459'],1:['259a'],
                    2:['258a','258b','259a','259b'],4:['258b','259a','259b'],5:['258a','259a']},
 ('B3','P2','P2'):{0:['0159','0259','0359'],2:['0259','2569'],3:['0159','0259','0359']},
 ('P3','P3','S1'):{},
 ('B2','B2','P3'):{0:['2459','268a'],1:['268b','269a'],4:['268a','269a','269b'],
                    5:['2689','268a','269a']},
}

def inspect(rows,fam):
    B=nx.Graph()
    B.add_nodes_from(range(30))
    B.add_edges_from((i,15+j) for i,v in enumerate(rows) for j in bits(v) if (i<7)!=(j<8))
    M=nx.bipartite.maximum_matching(B,top_nodes=range(15))
    if len(M)!=30: return None
    perm=[M[i]-15 for i in range(15)]
    nbs=[0]*32768
    critical={}; both={}
    for h in range(1,32768):
        b=h&-h; N=nbs[h]=nbs[h^b]|rows[b.bit_length()-1]
        if pc(h)>12: continue
        if pc(N)<pc(h)+3: return None
        if pc(N)!=pc(h)+3: continue
        for e,(x,y) in enumerate(fam.E):
            if h>>x&1 and not nbs[h^(1<<x)]>>y&1:
                w=(32767^N)|(1<<y)
                critical[e]=(h,w)
                if h>>7 and w>>8: both[e]=(h,w)
    return perm,critical,both

class Instance:
    def __init__(self,fam,mark):
        self.fam,self.mark=fam,mark
        F,G,E=fam.F,fam.G,fam.E
        g,opts,restr=fam.options(mark)
        N=len(opts)
        raw=np.ascontiguousarray(opts,dtype=np.int32)
        es=np.ascontiguousarray(E,dtype=np.int32)
        gg=np.ascontiguousarray(g,dtype=np.int32)
        comp=np.empty((N,N),dtype=np.uint8)
        lib.calculate(N,raw.ctypes.data,es.ctypes.data,gg.ctypes.data,comp.ctypes.data)
        self.ids=ids=IDPool()
        V=ids.id
        self.q=q=[V(('edge',e)) for e in range(12)]
        self.sl=sl=Solver(name='cadical195')
        add=sl.add_clause
        def le(xs,k,guard=()):
            if k<len(xs):
                for c in C(xs,k+1): add([*guard,*(-x for x in c)])
        def ge(xs,k,guard=()):
            if k:
                for c in C(xs,len(xs)-k+1): add([*guard,*c])
        def eq(xs,k,guard=()):
            le(xs,k,guard);ge(xs,k,guard)
        self.block=B=[[[V(('b',s,i,j)) for j in range(n)] for i in range(n)] for s,n in enumerate((7,8))]
        @lru_cache(None)
        def av(s,H,j):
            z=V(('av',s,H,j))
            xs=[B[s][i][j] for i in bits(H)]
            add([z,*xs])
            for w in xs: add([-z,-w])
            return z
        for s,n in enumerate((7,8)):
            ng=(F,G)[s]; b=B[s]
            for i in range(n): eq(b[i],g[7*s+i])
            for j in range(n): eq([r[j] for r in b],3+(j>=4))
            # Order support columns within each unlabeled class; the four
            # matching labels must be ordered on just one side.
            for j in range(n-1):
                if j==3 or (j<3 and s): continue
                guard=[]
                for i in range(n):
                    x,y=b[i][j:j+2]
                    add(guard+[-x,y])
                    if i+1<n:
                        z=V(('lex',s,j,i))
                        add(guard+[-x,-y,z]);add(guard+[x,y,z]); guard=[-z]
            for H in range(1,1<<n):
                Nhi=0
                for i in bits(H): Nhi|=ng[i]
                k=n+pc(Nhi)-pc(H)-3
                # Both expansion of a pure high side and Hall in the
                # mixed block upper-bound the number of avoiding lows.
                k=min(k,n-pc(H))
                if k<0: add([])
                elif k<n: le([av(s,H,j) for j in range(n)],k)
            for J in range(1,1<<(n-4)):
                for K in C(range(n),n-pc(J)-2):
                    add([b[i][4+j] for i in K for j in bits(J)])
        @lru_cache(None)
        def sig(s,H,v,w,other):
            z=V(('sig',s,H,v,w,other))
            eq([av(s,H,j) for j in range(4,7+s)],w,[-z])
            (ge if other else eq)([av(s,H,j) for j in range(4)],v,[-z])
            return z
        @lru_cache(None)
        def cover(I,J):
            z=V(('cover',I,J))
            for j in range(4): add([-z,av(0,I,j),av(1,J,j)])
            return z
        sels=[V(('opt',k)) for k in range(len(opts))]
        groups=[[] for _ in E]; doubles=[]
        for k,(e,I,J,t,u,a,b) in enumerate(opts):
            z=sels[k]
            groups[e].append(k)
            add([-z,q[e]])
            add([-z,sig(0,I,t,u,bool(a+b))])
            add([-z,sig(1,J,a,b,bool(t+u))])
            if t+u and a+b:
                add([-z,cover(I,J)]); doubles.append(z)
            forbidden,caps=restr[k]
            for other in bits(forbidden): add([-z,-q[other]])
            for mask,bound in caps: le([q[i] for i in bits(mask)],bound,[-z])
        add(doubles)
        for e,L in enumerate(groups):
            lits=[sels[k] for k in L]
            add([-q[e],*lits])
            if len(lits)>1:
                for cl in CardEnc.atmost(lits,bound=1,vpool=ids).clauses: add(cl)
        # Compressed support clauses enforce exact two-rectangle margin
        # compatibility. Dense relations are cheaper by forbidden pairs.
        for e,grp in enumerate(groups):
            if not grp: continue
            for ee in range(e):
                oth=groups[ee]
                if not oth: continue
                S=comp[np.ix_(grp,oth)]
                for ii,k in enumerate(grp):
                    cnt=int(S[ii].sum())
                    if cnt+2<=len(oth)-cnt:
                        add([-sels[k],-q[ee],*(sels[oth[j]] for j in np.flatnonzero(S[ii]))])
                    else:
                        for jj in np.flatnonzero(S[ii]==0):
                            add([-sels[k],-sels[oth[jj]]])
                for jj,k in enumerate(oth):
                    if int(S[:,jj].sum())<=3:
                        add([-sels[k],-q[e],*(sels[grp[i]] for i in np.flatnonzero(S[:,jj]))])
        self.level={}
        for size in (5,6,7,8):
            act=V(('level',size)); self.level[size]=act
            ge(q,size,[-act]);le(q,size,[-act])
        if fam.f in pending8:
            choices=[]
            for text in pending8[fam.f].get(mark,[]):
                z=V(('pending',text));choices.append(z)
                for c in text: add([-z,-q[int(c,16)]])
            add([-self.level[8],*choices])
        self.size=N

    def query(self,k,budget):
        sl=self.sl; B=self.block
        for attempt in range(50):
            if time.monotonic()-start>273: return 'UNKNOWN',None
            sl.conf_budget(budget)
            ans=sl.solve_limited(assumptions=[self.level[k]])
            if ans is not True: return ('UNSAT' if ans is False else 'UNKNOWN'),None
            pos={v for v in sl.get_model() if v>0}
            m=[[sum(1<<j for j,z in enumerate(row) if z in pos) for row in b] for b in B]
            rows=[f|(v<<8) for f,v in zip(self.fam.F,m[0])]
            rows.extend(z|((1<<(8+i)) if i<4 else 0) for i,z in enumerate(tr(m[1],8)))
            neighborhoods=[0]*32768; cuts=set()
            for h in range(1,32768):
                z=h&-h; J=neighborhoods[h]=neighborhoods[h^z]|rows[z.bit_length()-1]
                if pc(h)<=12 and pc(J)<pc(h)+3:
                    cut=[]
                    for i in bits(h):
                        for j in bits(32767^J):
                            if i<7 and j>=8: cut.append(B[0][i][j-8])
                            if i>=7 and j<8: cut.append(B[1][j][i-7])
                    cuts.add(tuple(cut))
            if cuts:
                for cut in cuts: sl.add_clause(list(cut))
                continue
            info=inspect(rows,self.fam)
            assert info
            perm,score,both=info
            assert len(score)>=k and both
            return 'SAT',(rows,perm,score,both)
        return 'UNKNOWN',None

families=[Family(f) for f in forests]
cases=[(fam,mark) for fam in families for mark in range(7)
       if min(a[mark] for a,_ in fam.aut)==mark]
assert len(cases)==42
# Rotate across shapes rather than spending the time limit on one mark.
cases.sort(key=lambda fm:(fm[1],forests.index(fm[0].f)))
upper={(fam.f,m):8 for fam,m in cases}
for fam,m in cases:
    if fam.f in pending8 and m not in pending8[fam.f]: upper[fam.f,m]=7
    if 'S1' in fam.f and 'S4' in fam.f: upper[fam.f,m]=6
best=4
statuses=Counter()
last=None
for passno in range(3):
    for fam,mark in cases:
        key=(fam.f,mark)
        if time.monotonic()-start>269: break
        if upper[key]<=best: continue
        inst=Instance(fam,mark)
        if passno==0:
            levels=[8, max(5,best+1), 7, 6]
            budget=750
        else:
            levels=list(range(upper[key],best,-1))
            budget=5000 if passno==1 else 25000
        seen=set()
        for k in levels:
            if k in seen or k>upper[key] or k<=best: continue
            seen.add(k)
            status,result=inst.query(k,budget)
            statuses[k,status]+=1
            if status=='UNSAT':
                # If a matrix reaches k with a mixed witness, it can select
                # exactly k witnesses including that one.
                upper[key]=min(upper[key],k-1)
            if result:
                rows,perm,score,both=result
                if len(score)>best:
                    best=len(score)
                    D=nx.DiGraph()
                    D.add_nodes_from(range(15))
                    D.add_edges_from((i,v) for i,r in enumerate(rows) for v,c in enumerate(perm)
                                     if v!=i and r>>c&1)
                    heavy={(u,v) for u,v in D.edges if D.out_degree(u)>3 and D.in_degree(v)>3}
                    checked=0; crit=set()
                    for z in range(3):
                        for S in C(range(15),z):
                            H=D.copy();H.remove_nodes_from(S)
                            assert nx.is_strongly_connected(H)
                            checked+=1
                            for u,v in heavy:
                                if not H.has_edge(u,v): continue
                                H.remove_edge(u,v)
                                if not nx.has_path(H,u,v): crit.add((u,v))
                                H.add_edge(u,v)
                    assert len(heavy)==12 and checked==121 and len(crit)==best
                    last=dict(forest=fam.f,mark=mark,rows=rows,matching=perm,
                              critical=sorted(crit),both=next(iter(both.items())),checks=checked)
                    print('VERIFIED BEST',best,last,flush=True)
        inst.sl.delete()
        print('MARK',passno,key,'options',inst.size,'upper',upper[key],'best',best,
              'seconds',round(time.monotonic()-start,1),flush=True)
    if max(upper.values())<=best or time.monotonic()-start>269: break
print('FINAL interval',best,max(upper.values()),'upper histogram',dict(Counter(upper.values())),
      'queries',dict(statuses),'best new object',last,flush=True)
td.cleanup()
```

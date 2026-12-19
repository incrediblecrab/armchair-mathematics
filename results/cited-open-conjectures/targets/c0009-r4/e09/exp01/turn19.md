```python
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Timer
from time import monotonic
import subprocess
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Resolve the 14 outstanding representative (cut,anchor) cases for a
# cyclically contiguous degree-27 neighborhood. In these cases the true
# linear cut is outside the core, so all 2,116 core words can be listed.
start = monotonic()
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U=unsigned long long;
using G=array<U,40>;
U bit(int i){return 1ULL<<i;}
int pc(U t){return __builtin_popcountll(t);}
int lb(U t){return __builtin_ctzll(t);}
void edge(G&g,int i,int j){g[i]|=bit(j);g[j]|=bit(i);}
bool redunits(const G&r,G&b,int n){
    int L[40][40],R[40][40],A[40][40],B[40][40];
    for(int i=n-1;i>=0;--i){
        L[i][i]=R[i][i]=1;
        for(int j=i+1;j<n;++j){
            bool e=r[i]&bit(j);
            L[i][j]=max(L[i][j-1],1+e*R[i+1][j]);
            R[i][j]=max(R[i+1][j],1+e*L[i][j-1]);
            if(max(L[i][j],R[i][j])>=10)return false;
        }
    }
    for(int i=0;i<n;++i)for(int j=n-1;j>i;--j){
        int a=0,c=0;
        if(j+1<n){
            a=A[i][j+1];if(r[i]&bit(j+1))a=max(a,B[i][j+1]+1);
        }
        if(i){
            c=B[i-1][j];if(r[j]&bit(i-1))c=max(c,A[i-1][j]+1);
        }
        A[i][j]=a;B[i][j]=c;
        if(max(a+1+R[i+1][j],c+1+L[i][j-1])>=10)edge(b,i,j);
    }
    return true;
}
bool blueunits(G&r,const G&b){
    for(int i=0;i<40;++i){
        U one=0,two=0,three=0;
        for(int h=1;h<40;++h){
            int j=i+h;if(j>=40)j-=40;
            if(three&b[j]){
                if(b[i]&bit(j))return false;
                edge(r,i,j);
            }
            if(two&b[j])three|=bit(j);
            if(one&b[j])two|=bit(j);
            if(b[i]&bit(j))one|=bit(j);
        }
    }
    return true;
}
// Edges common to every possible perfect matching must already be blue.
// For one perfect matching, its edge can be changed precisely when its
// matched pair belongs to a nontrivial alternating cycle.
bool hall(const G&r,G&b,U p,U q){
    int v[9],w[9],n=0;for(U t=p;t;t&=t-1)v[n++]=lb(t);
    n=0;for(U t=q;t;t&=t-1)w[n++]=lb(t);
    int mate[9];fill_n(mate,9,-1);
    auto aug=[&](auto&&self,int i,int&seen)->bool{
        for(int j=0;j<9;++j)if(!(seen&(1<<j)) && !(r[v[i]]&bit(w[j]))){
            seen|=1<<j;
            if(mate[j]<0||self(self,mate[j],seen)){mate[j]=i;return true;}
        }
        return false;
    };
    for(int i=0;i<9;++i){int seen=0;if(!aug(aug,i,seen))return false;}
    int reach[9]{};
    for(int i=0;i<9;++i)for(int j=0;j<9;++j)
        if(!(r[v[i]]&bit(w[j])))reach[i]|=1<<mate[j];
    for(int k=0;k<9;++k)for(int i=0;i<9;++i)
        if(reach[i]&(1<<k))reach[i]|=reach[k];
    for(int j=0;j<9;++j){
        int i=mate[j];bool cycle=false;
        for(int h=0;h<9;++h)if(h!=i && (reach[i]&(1<<h)) && (reach[h]&(1<<i)))cycle=true;
        if(!cycle)edge(b,v[i],w[j]);
    }
    return true;
}
int cut,anchor,word[27],words=0;
bool prefixes[1<<19];
int lin(int i){return (i+40-cut)%40;}
bool close(G&r,G&b,const array<U,3>&Q){
    U all=bit(40)-1;
    for(;;){
        G rr=r,bb=b;
        if(!redunits(r,b,40)||!blueunits(r,b))return false;
        for(int i=0;i<3;++i)for(int j=i+1;j<3;++j)if(!hall(r,b,Q[i],Q[j]))return false;
        // A blue edge x<y in the exterior cannot meet the end and the
        // start, respectively, of the same disjoint forward three-chain.
        for(int x=27;x<40;++x)for(int y=x+1;y<40;++y)
            if(pc(b[lin(x)]&Q[2])+pc(b[lin(y)]&Q[0])>9)
                edge(r,lin(x),lin(y));
        int reds=0;
        for(int i=0;i<40;++i){
            if(r[i]&b[i])return false;
            if(pc(b[i])>27)return false;
            reds+=pc(r[i]);
            if(pc(b[i])==27)r[i]|=all&~(bit(i)|b[i]);
        }
        if(reds>568)return false;
        // Symmetrize red degree consequences.
        for(int i=0;i<40;++i)for(U t=r[i];t;t&=t-1)r[lb(t)]|=bit(i);
        if(rr==r && bb==b)return true;
    }
}
void test(){
    G r{},b{};array<U,3> Q{};
    for(int i=0;i<27;++i){
        Q[word[i]]|=bit(lin(i));edge(b,lin(i),lin(anchor));
        for(int j=0;j<i;++j)if(word[j]>=word[i])edge(r,lin(j),lin(i));
    }
    G tmp{};if(!redunits(r,tmp,40))return;++words;
    for(int x=27;x<40;++x)if(x!=anchor)edge(r,lin(anchor),lin(x));
    if(!close(r,b,Q))return;
    printf("%llu %llu",Q[0],Q[2]);
    for(auto g:{r,b})for(U t:g)printf(" %llu",t);
    puts("");
}
void dfs(int d,int a,int b,int c){
    if(d==27){test();return;}
    if(prefixes[2*a]&&prefixes[2*b]){
        word[d]=0;dfs(d+1,2*a,2*b,c);
    }
    if(prefixes[2*a+1]&&prefixes[2*c]){
        word[d]=1;dfs(d+1,2*a+1,b,2*c);
    }
    if(prefixes[2*b+1]&&prefixes[2*c+1]){
        word[d]=2;dfs(d+1,a,2*b+1,2*c+1);
    }
}
int main(int argc,char**argv){
    cut=atoi(argv[1]);anchor=atoi(argv[2]);
    int count=0;
    for(int z=0;z<(1<<18);++z)if(__builtin_popcount(unsigned(z))==9){
        int w[18];G r{},b{};
        for(int i=0;i<18;++i){
            w[i]=(z>>i)&1;
            for(int j=0;j<i;++j)if(w[j]>=w[i])edge(r,j,i);
        }
        if(!redunits(r,b,18))continue;
        int p=1;for(int x:w){p=2*p+x;prefixes[p]=true;}++count;
    }
    assert(count==46);
    dfs(0,1,1,1);assert(words==2116);
}
'''
# Use an explicit terminal guard before indexing the binary prefix trie.
cpp = cpp.replace("if(prefixes[2*a]&&prefixes[2*b])",
                  "if(a<(1<<18)&&b<(1<<18)&&prefixes[2*a]&&prefixes[2*b])").replace(
    "if(prefixes[2*a+1]&&prefixes[2*c])",
    "if(a<(1<<18)&&c<(1<<18)&&prefixes[2*a+1]&&prefixes[2*c])").replace(
    "if(prefixes[2*b+1]&&prefixes[2*c+1])",
    "if(b<(1<<18)&&c<(1<<18)&&prefixes[2*b+1]&&prefixes[2*c+1])")

class Formula:
    def __init__(self,n=0): self.n,self.cl=n,[]
    def var(self): self.n+=1; return self.n
    def add(self,*l): self.cl.append(list(l))
    def cap(self,l,k):
        enc=CardEnc.atmost(l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=enc.nv; self.cl.extend(enc.clauses)

N=40
V=range(N)
f=Formula()
E=[[0]*N for _ in V]
pairs=list(combinations(V,2))
for i,j in pairs: E[i][j]=E[j][i]=f.var()
two={}
for i in V:
    for j in range(i+2,N):
        z=two[i,j]=f.var()
        for h in range(i+1,j): f.add(-E[i][h],-E[h][j],z)
for i in V:
    for j in range(i+4,N):
        for h in range(i+2,j-1): f.add(-E[i][j],-two[i,h],-two[h,j])
for i in V: f.cap([E[i][j] for j in V if j!=i],27)
L,R={},{}
for t in range(2,11):
    for d in range(t-1,N):
        for i in range(N-d):
            j=i+d
            for H,J,sm,inn in ((L,R,(i,j-1),(i+1,j)),(R,L,(i+1,j),(i,j-1))):
                head=[] if t==10 else [f.var()]
                f.add(E[i][j],*([-J[t-1,*inn]] if t>2 else []),*head)
                if head:
                    H[t,i,j]=head[0]
                    if (t,*sm) in H: f.add(-H[t,*sm],*head)

def verify(model):
    yes={v for v in model if v>0}
    b=[[i!=j and E[i][j] in yes for j in V] for i in V]
    t=[[int(i!=j and not b[i][j]) for j in V] for i in V]
    for _ in range(3,11):
        t=[[sum(t[j][h] for h in range(min(i,j)+1,max(i,j))) if i!=j and not b[i][j]
            else 0 for j in V] for i in V]
    I=sum(t[i][j] for i,j in pairs); Rn=sum(t[j][i] for i,j in pairs)
    C=sum(b[a][v] and b[v][c] and b[c][d] and b[d][e] and b[e][a]
          for a,v,c,d,e in combinations(V,5))
    print("CANDIDATE blue upper-triangle row masks in true linear order, absolute bits",
          [sum(1<<j for j in range(i+1,N) if b[i][j]) for i in V],
          "independent I,R,C",I,Rn,C,flush=True)
    assert (I,Rn,C)==(0,0,0)
    raise SystemExit

def ask(s,ass,sec):
    timer=Timer(sec,s.interrupt); timer.start()
    try: ans=s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel(); timer.join(); s.clear_interrupt()
    if ans: verify(s.get_model())
    return ans

def extra(g,cut):
    K=[(i-cut)%40 for i in range(27)]
    X=[(i-cut)%40 for i in range(27,40)]
    g.cap([-E[i][j] for i,j in combinations(X,2)],68)
    for i,j in combinations(K,2):
        for h in range(i+2,j): g.add(-two[i,h],-E[h][j])
    for U,W in ((K,X),(X,K)):
        for t,y in enumerate(W):
            left={i:g.var() for i in U}; right={i:g.var() for i in U}
            for i in U:
                for x in W[:t]: g.add(-E[i][x],-E[x][y],left[i])
                for x in W[t+1:]: g.add(-E[i][x],-E[x][y],right[i])
            for i,j in combinations(U,2): g.add(-E[i][j],-left[j],-right[i])

def bits(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z^=a

def solve_cell(exe,cut,anchor,deadline):
    text=subprocess.check_output([exe,str(cut),str(anchor)],text=True)
    rows=[]
    for line in text.splitlines():
        p,q,*adj=map(int,line.split())
        masks=[]
        for side in (adj[:40],adj[40:]):
            # E's indices are contiguous along each upper-triangle row.
            masks.append(sum((side[i]>>(i+1))<<E[i][i+1] for i in range(39)))
        rows.append((p,q,*masks))
    n=len(rows)
    if not n: return (0,0,[])
    rows.sort()
    g=Formula(f.n); extra(g,cut)
    leaves=[]
    # Factor units common to whole groups of words so the solver can
    # refute a group without having to branch down to an individual word.
    def tree(lo,hi,inred,inblue):
        z=g.var()
        rr,bb=rows[lo][2:]
        for t in range(lo+1,hi):
            rr&=rows[t][2]; bb&=rows[t][3]
        for x in bits(rr&~inred): g.add(-z,-x)
        for x in bits(bb&~inblue): g.add(-z,x)
        if hi-lo>1:
            mid=(lo+hi)//2
            a=tree(lo,mid,rr,bb); b=tree(mid,hi,rr,bb)
            g.add(-z,a,b); g.add(-a,z); g.add(-b,z)
        else: leaves.append((z,rows[lo][:2]))
        return z
    root=tree(0,n,0,0); g.add(root)
    with Solver(name='m22',bootstrap_with=f.cl) as s:
        s.append_formula(g.cl)
        if ask(s,[],max(.1,min(4,(deadline-monotonic())*.4))) is False: return n,n,[]
        todo=leaves
        for budget in (100,450,1800):
            left=[]
            for j,(z,w) in enumerate(todo):
                if monotonic()>deadline: left+=todo[j:]; break
                s.conf_budget(budget)
                ans=s.solve_limited(assumptions=[z])
                if ans: verify(s.get_model())
                if ans is False: s.add_clause([-z])
                else: left.append((z,w))
            todo=left
            if not todo or monotonic()>deadline: break
        if todo and monotonic()+.2<deadline:
            s.conf_budget(-1)
            if ask(s,[],deadline-monotonic()) is False: todo=[]
    return n,n-len(todo),[w for _,w in todo]

cases=[(32,x) for x in (32,33,35)]+[(33,x) for x in (33,32,34,31,35,30,29,28,27,38,39)]
with TemporaryDirectory() as d:
    p=Path(d); (p/"filter.cpp").write_text(cpp)
    exe=str(p/"filter")
    subprocess.run(["c++","-O3","-std=c++17",str(p/"filter.cpp"),"-o",exe],check=True)
    complete=0; open_cases={}
    for idx,(cut,anchor) in enumerate(cases):
        now=monotonic()
        if now-start>264: break
        deadline=min(start+272,now+(start+266-now)/(len(cases)-idx))
        n,closed,left=solve_cell(exe,cut,anchor,deadline)
        if not left: complete+=1
        else: open_cases[cut,anchor]=len(left)
        print("cut,anchor",cut,anchor,"of 2116 words closure rejects",2116-n,
              "completion UNSAT",closed,"unresolved",len(left),
              "residual (level-0,level-2) absolute linear masks" if len(left)<=12 else "first 3 masks",
              left if len(left)<=12 else left[:3],"elapsed",round(monotonic()-start,1),flush=True)
    print("Exact interval exclusions including reflections:",492+2*complete,"/ 520;",
          "tested open representatives and their remaining word counts:",open_cases)
```

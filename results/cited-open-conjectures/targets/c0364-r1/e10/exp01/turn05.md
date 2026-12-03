```python
import itertools, subprocess, tempfile, time
from pathlib import Path

# Proper Horn triples, computed independently from the LR word rule.
def lr_one(L,M,N):
    n=len(L)
    if any(a>b for a,b in zip(L,N)): return False
    G=[[0]*w for w in N]; used=[0]*n
    cells=[(i,j) for i in range(n) for j in range(N[i]-1,L[i]-1,-1)]
    count=0
    def visit(t):
        nonlocal count
        if t==len(cells):
            count+=1
            return
        i,j=cells[t]
        low=1+(G[i-1][j] if i else 0)
        high=G[i][j+1] if j+1<N[i] else i+1
        for v in range(low,high+1):
            k=v-1
            if used[k]==M[k] or (k and used[k]==used[k-1]): continue
            G[i][j]=v; used[k]+=1
            visit(t+1)
            G[i][j]=0; used[k]-=1
            if count>=2: return
    visit(0)
    return count==1

horn=[]
for n in [1,7,2,6,3,5,4]:
    S=list(itertools.combinations(range(8),n))
    tau={s:tuple(reversed([u-i for i,u in enumerate(s)])) for s in S}
    groups={}
    for s in S: groups.setdefault(sum(tau[s]),[]).append(s)
    for i in S:
        for j in S:
            for k in groups.get(sum(tau[i])+sum(tau[j]),()):
                if lr_one(tau[i],tau[j],tau[k]):
                    # Ensures componentwise monotonicity in the inner gaps.
                    assert all(a<=b for a,b in zip(i,k))
                    horn.append(tuple(sum(1<<x for x in s) for s in (i,j,k)))
assert len(horn)==8499
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using V=array<int,5>;
using Part=array<int,9>;
struct Word {V t; int f;};
struct Horn {int i,j,k;};
vector<Horn> H;
int m,goal,p,q,rr,muCost;
Part mu{},b{};
int a[9][9]{}, row[9][24]{};
map<Part,vector<Word>> groups;
unsigned long long words[6],tested[5],low[5],nodes,upperLeaves,cutCost,cutHorn,covered;
int contents,ngroups;
int cost(const Part &x){
    int c=0;
    for(int i=1;i<=8;i++) for(int j=i+1;j<=8;j++) c+=x[i]==x[j];
    return c;
}
void record(){
    int d=0,md=0;
    for(int i=1;i<=7;i++){
        d+=mu[i]-b[i]; md=max(md,d);
        if(d<((i>=2 && i<=6)?2:1)) return;
    }
    if(md<4 || b[3]>m-1) return;
    V t{};
    for(int i=3;i<=7;i++){
        int next=0,prev=0;
        for(int j=1;j<=i+1;j++){
            next+=a[i+1][j]; t[i-3]=max(t[i-3],next-prev); prev+=a[i][j];
        }
        if(t[i-3]>m) abort();
    }
    int f=(p==4 && q==5)?rr-6:(p==5 && q==6)?rr-7+3:5;
    words[f]++;
    groups[b].push_back({t,f});
}
// The k-th companion row lists, in sorted order, the original row
// of every occurrence of k. Strict columns are exactly the ballot rule.
void fill(int k,int col){
    if(k==8 || !mu[k]){record();return;}
    if(col==mu[k]){
        if(k==3) rr=row[3][col-1];
        fill(k+1,0); return;
    }
    int from=max(col?row[k][col-1]:k,row[k-1][col]+1);
    for(int v=from;v<=8;v++){
        row[k][col]=v; a[v][k]++; b[v]++;
        fill(k,col+1);
        b[v]--; a[v][k]--;
    }
}
bool le(const V &v,const V &w){
    for(int i=0;i<5;i++) if(v[i]>w[i]) return false;
    return true;
}
bool shapes(V g,Part &L,Part &N){
    // g_i=m+1 represents [m+1,infinity); at 8m+8 every Horn
    // inequality involving such an increasing gap is already strict.
    for(int i=7;i>=1;i--){
        int x=i<3?0:g[i-3]; if(x==m+1) x=8*m+8;
        L[i]=L[i+1]+x;
    }
    for(int i=1;i<=8;i++) N[i]=L[i]+b[i];
    for(int i=1;i<8;i++) if(N[i]<N[i+1]) abort();
    int cL=cost(L),cN=cost(N);
    return L[1]>=5 && cL<=9 && cN<=9 && cL+muCost+cN<=13;
}
bool strict(const Part &L,const Part &N){
    int ls[256]{},ms[256]{},ns[256]{};
    for(int s=1;s<256;s++){
        int i=__builtin_ctz((unsigned)s)+1,t=s&(s-1);
        ls[s]=ls[t]+L[i]; ms[s]=ms[t]+mu[i]; ns[s]=ns[t]+N[i];
    }
    for(auto h:H) if(ls[h.i]+ms[h.j]<=ns[h.k]) return false;
    return true;
}
void partout(const Part &x){
    for(int i=1;i<=8;i++) cout<<' '<<x[i];
    cout<<" |";
}
void certify(const vector<Word> &ws,V lo,V hi,int f){
    nodes++;
    Part L{},N{};
    if(!shapes(hi,L,N)){cutCost++;return;}
    int nlo=0,nhi=0;
    V need=lo;
    for(auto &w:ws){
        if(le(w.t,lo) && ++nlo==goal){covered++;return;}
        if(nhi<goal && le(w.t,hi)){
            nhi++; for(int i=0;i<5;i++) need[i]=max(need[i],w.t[i]);
        }
    }
    if(nhi<goal){
        upperLeaves++;
        if(!strict(L,N)){cutHorn++;return;}
        cout<<"BELOW target "<<goal<<" flag "<<f<<" count "<<nhi<<" L,M,N |";
        partout(L);partout(mu);partout(N);cout<<endl;
        exit(17);
    }
    // Above 'need' there are goal explicit words. Partition its
    // complement by the first coordinate that is too small.
    for(int i=0;i<5;i++) if(lo[i]<need[i]){
        V h=hi; h[i]=need[i]-1; certify(ws,lo,h,f);
        lo[i]=need[i];
    }
}
void content(){
    muCost=cost(mu);
    if(muCost>9) return;
    contents++; groups.clear();
    for(p=4;p<=6;p++) for(q=p+1;q<=7;q++){
        for(int u=0;u<m;u++){
            row[1][u]=u==m-1?p:1; row[2][u]=u==m-1?q:2;
        }
        a[1][1]=a[2][2]=b[1]=b[2]=m-1;
        a[p][1]++;a[q][2]++;b[p]++;b[q]++;
        fill(3,0);
        a[p][1]--;a[q][2]--;b[p]--;b[q]--;
    }
    V top;top.fill(m+1);
    for(auto &[lengths,ws]:groups){
        b=lengths; ngroups++;
        stable_sort(ws.begin(),ws.end(),[](auto &x,auto &y){
            int sx=0,sy=0; for(int i=0;i<5;i++){sx+=x.t[i];sy+=y.t[i];}
            return sx!=sy?sx<sy:x.t<y.t;
        });
        array<vector<V>,5> bases;
        for(auto &w:ws) if(w.f<5){
            auto &bs=bases[w.f]; bool redundant=false;
            for(auto &s:bs) if(le(s,w.t)){redundant=true;break;}
            if(!redundant) bs.push_back(w.t);
        }
        for(int f=0;f<5;f++) for(auto &t:bases[f]){
            tested[f]++; int ct=0;
            for(auto &u:ws) if(le(u.t,t) && ++ct==goal) break;
            if(ct>=goal) continue;
            low[f]++;certify(ws,t,top,f);
        }
    }
    b.fill(0);
}
void gen(int i){
    if(i==8){content();return;}
    for(mu[i]=0;mu[i]<=mu[i-1];mu[i]++) gen(i+1);
}
int main(int argc,char **argv){
    m=atoi(argv[1]);goal=atoi(argv[2]);
    Horn h;while(cin>>h.i>>h.j>>h.k) H.push_back(h);
    if(H.size()!=8499 || m>=24) abort();
    mu[1]=mu[2]=mu[3]=m;
    gen(4);
    cout<<"COMPLETE mu1="<<m<<" lambda1 unbounded; target="<<goal<<" contents="<<contents
        <<" rowlength groups="<<ngroups<<" flags ordered 456,457,458,567,568,other"<<endl;
    cout<<"companion words";for(auto x:words) cout<<" "<<x;
    cout<<"\nminimal flagged orthants";for(auto x:tested) cout<<" "<<x;
    cout<<"\northants needing screens or subdivisions";for(auto x:low) cout<<" "<<x;
    cout<<"\nrecursive boxes="<<nodes<<" upper cost/width cuts="<<cutCost
        <<" upper Horn cuts="<<cutHorn<<" small upper fibers="<<upperLeaves
        <<" lower count cuts="<<covered<<endl;
}
'''
data="".join("%d %d %d\n"%t for t in horn)
with tempfile.TemporaryDirectory(prefix="lr8_threshold_") as tmp:
    path=Path(tmp)
    (path/"count.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"count.cpp"),"-o",str(path/"count")],check=True)
    end=time.monotonic()+265
    for m in (5,6,7,8):
        start=time.monotonic()
        if end-start<8: break
        try:
            run=subprocess.run([str(path/"count"),str(m),"4"],input=data,text=True,
                               stdout=subprocess.PIPE,timeout=end-start)
        except subprocess.TimeoutExpired:
            print("width",m,"unfinished",flush=True);break
        print(run.stdout,"seconds",round(time.monotonic()-start,2),flush=True)
        if run.returncode: print("returncode",run.returncode);break
```

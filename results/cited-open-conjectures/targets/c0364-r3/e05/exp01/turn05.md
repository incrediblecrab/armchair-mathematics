```python
# Close the single remaining rank-8 orbit with a standalone verifier.
# Each four-point leaf checks all 84 inequalities on each of four distinct
# corrections. Each kernel leaf checks its nonzero vector over Z. There is
# no finite upper bound on the slacks of the hive being tested.
import itertools
import shutil
import subprocess
import tempfile
from pathlib import Path
import sympy as sp

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
constexpr int N=8,D=21,M=84,S=45,P=1009;
using Vec=array<int,S>;
using Four=array<int,4>;
int id[S],ed[S][S],up[9][9],le[9][9],ri[9][9],iv[P];
Vec parity{},v{};
vector<Four> R,eq;
struct Box {array<int,M> l{},h{};}; // h=-1 is infinity
array<Vec,4> witness;
int found,work,maxdepth,maxlower;
long long visits,nfour,nker,ncontr,forced,split;
auto start_time=chrono::steady_clock::now();
int pt(int k,int i){return k*(k+1)/2+i;}
int add(int a,int b,int c,int d){
    int j=R.size();ed[a][b]=ed[b][a]=j;R.push_back({a,b,c,d});return j;
}
int slack(const Four &r,const Vec &v){return v[r[0]]+v[r[1]]-v[r[2]]-v[r[3]];}
void init(int mask){
    fill(id,id+S,-1);
    for(auto &a:ed)fill(a,a+S,-1);
    int d=0;
    for(int k=2;k<N;k++)for(int i=1;i<k;i++){
        id[pt(k,i)]=d;parity[pt(k,i)]=(mask>>d++)&1;
    }
    assert(d==D);
    for(int k=0;k<N-1;k++)for(int i=0;i<=k;i++)
        up[k][i]=add(pt(k+1,i),pt(k+1,i+1),pt(k,i),pt(k+2,i+1));
    for(int k=1;k<N;k++)for(int i=0;i<k;i++){
        le[k][i]=add(pt(k,i+1),pt(k+1,i+1),pt(k,i),pt(k+1,i+2));
        ri[k][i]=add(pt(k,i),pt(k+1,i+1),pt(k,i+1),pt(k+1,i));
    }
    assert(R.size()==M);
    int dx[]={1,0,-1,-1,0,1},dy[]={0,1,1,0,-1,-1};
    for(int k=2;k<N;k++)for(int i=1;i<k;i++){
        int e[6];
        for(int t=0;t<6;t++){
            e[t]=ed[pt(k,i)][pt(k+dx[t]+dy[t],i+dx[t])];assert(e[t]>=0);
        }
        for(int t=0;t<3;t++){
            Four q={e[t],e[(t+1)%6],e[t+3],e[(t+4)%6]};
            // Confirm the balance identity including boundary columns.
            Vec coeff{};
            for(int z=0;z<4;z++)for(int j=0;j<4;j++)
                coeff[R[q[z]][j]]+=(z<2?1:-1)*(j<2?1:-1);
            assert(coeff==Vec{});eq.push_back(q);
        }
    }
    iv[1]=1;for(int a=2;a<P;a++)iv[a]=P-(P/a)*iv[P%a]%P;
}
void accept(const Box &w){
    for(int i=0;i<S;i++){
        assert(id[i]>=0 || v[i]==0);
        assert((v[i]-parity[i])%2==0);
    }
    for(int j=0;j<M;j++)assert(slack(R[j],v)+w.l[j]>=0);
    for(int j=0;j<found;j++)assert(witness[j]!=v);
    witness[found++]=v;
}
void row(const Box &w,int k){
    if(found==4 || ++work>50000)return;
    const int *b=&v[pt(k+1,0)];
    if(k==0){
        if(b[0]+b[1]+w.l[up[0][0]]>=v[pt(2,1)])accept(w);
        return;
    }
    int dl[9],du[9],lo[9],hi[9];
    lo[k]=hi[k]=0;
    for(int i=k;i>=0;i--){
        if(i<k){
            dl[i]=b[i+2]-b[i+1]-w.l[le[k][i]];
            du[i]=b[i+1]-b[i]+w.l[ri[k][i]];
            int p=parity[pt(k,i)]^parity[pt(k,i+1)];
            if((dl[i]&1)!=p)++dl[i];
            if((du[i]&1)!=p)--du[i];
            if(dl[i]>du[i])return;
            lo[i]=lo[i+1]-du[i];hi[i]=hi[i+1]-dl[i];
        }
        if(k+2<=N){
            int u=b[i]+b[i+1]-v[pt(k+2,i+1)]+w.l[up[k][i]];
            if((u&1)!=parity[pt(k,i)])--u;
            hi[i]=min(hi[i],u);
        }
        if(lo[i]>hi[i])return;
    }
    if(lo[0]>0 || hi[0]<0)return;
    auto place=[&](auto &self,int i)->void{
        if(found==4 || ++work>50000)return;
        if(i==k){row(w,k-1);return;}
        int prev=v[pt(k,i-1)],left=max(lo[i],prev+dl[i-1]);
        int right=min(hi[i],prev+du[i-1]);
        for(int a=left;a<=right && found<4 && work<=50000;a+=2){
            v[pt(k,i)]=a;self(self,i+1);
        }
    };
    place(place,1);
}
bool kernel(const Box &w){
    int A[D][D]{},rank=0;
    for(int j=0;j<M;j++)if(!w.l[j]){
        int b[D]{};
        for(int t=0;t<4;t++)if(id[R[j][t]]>=0)b[id[R[j][t]]]+=(t<2?1:-1);
        for(int k=0;k<D;k++){
            int x=(b[k]%P+P)%P;if(!x)continue;
            if(A[k][k]){
                for(int s=k+1;s<D;s++)b[s]=(b[s]-x*A[k][s])%P;
            }else{
                A[k][k]=1;
                for(int s=k+1;s<D;s++)A[k][s]=(b[s]%P)*iv[x]%P;
                if(++rank==D)return false;
                break;
            }
        }
    }
    for(int q=0;q<D;q++)if(!A[q][q]){
        int a[D]{};a[q]=1;
        for(int k=D-1;k>=0;k--)if(A[k][k]){
            long long y=0;
            for(int s=k+1;s<D;s++)y-=A[k][s]*a[s];
            a[k]=(y%P+P)%P;if(a[k]>P/2)a[k]-=P;
        }
        Vec z{};for(int i=0;i<S;i++)if(id[i]>=0)z[i]=a[id[i]];
        assert(z!=Vec{});
        bool ok=true;
        for(int j=0;j<M;j++)if(!w.l[j] && slack(R[j],z)!=0){ok=false;break;}
        if(ok)return true;
    }
    return false;
}
bool verify(Box w,int depth,bool testkernel){
    visits++;maxdepth=max(maxdepth,depth);
    if((visits&8191)==0 &&
       chrono::duration<double>(chrono::steady_clock::now()-start_time).count()>195)
        return false;
    found=work=0;row(w,N-1);
    if(found==4){nfour++;return true;}
    if(testkernel && kernel(w)){nker++;return true;}
    int best=100000000,a=-1,b=-1,sx=0,sy=0;
    for(auto e:eq){
        int x=e[0],y=e[1],u=e[2],v=e[3];
        int delta=w.l[u]+w.l[v]-w.l[x]-w.l[y];
        if(!delta)continue;
        if(delta<0){swap(x,u);swap(y,v);delta=-delta;}
        assert(delta%2==0);
        // Only compare room with delta, never replace infinity by a hive bound.
        int rx=w.h[x]<0?delta:min(delta,w.h[x]-w.l[x]);
        int ry=w.h[y]<0?delta:min(delta,w.h[y]-w.l[y]);
        assert(rx>=0 && ry>=0);
        if(rx+ry<delta){ncontr++;return true;}
        if(rx<ry){swap(x,y);swap(rx,ry);}
        int ax,ay;
        if(ry<delta){ax=delta-ry;ay=0;}
        else{ax=2*((delta/2+1)/2);ay=delta-ax+2;}
        assert(ax>=2 && !(ax%2) && !(ay%2));
        if(w.l[x]+ax>40 || (ay && w.l[y]+ay>40))continue;
        int score=(ay?10000:0)+100*max(w.l[x]+ax,ay?w.l[y]+ay:0)
                  +(ay?min(w.l[x],w.l[y]):0);
        if(score<best){best=score;a=x;b=y;sx=ax;sy=ay;}
    }
    if(a<0){
        cout<<"UNCLOSED lower slacks";for(int t:w.l)cout<<" "<<t;
        cout<<" corrections found "<<found<<" work "<<work<<endl;return false;
    }
    maxlower=max({maxlower,w.l[a]+sx,sy?w.l[b]+sy:0});
    Box first=w;first.l[a]+=sx;
    if(!sy){forced++;return verify(first,depth+1,w.l[a]==0);}
    split++;
    if(!verify(first,depth+1,w.l[a]==0))return false;
    w.h[a]=w.l[a]+sx-2; // The complementary branch; old upper >= new upper.
    bool test=w.l[b]==0;w.l[b]+=sy;return verify(w,depth+1,test);
}
int main(){
    init(31744);Box w;w.h.fill(-1);
    for(int j=0;j<M;j++)w.l[j]=(slack(R[j],parity)%2+2)%2;
    bool closed=verify(w,0,true);
    if(closed){
        assert(nfour+nker+ncontr==split+1);
        assert(visits==2*split+forced+1);
    }
    cout<<"mask 31744 closed="<<closed<<" nodes="<<visits<<" splits="<<split
        <<" forced="<<forced<<" leaves [four,kernel,contradiction]="
        <<nfour<<","<<nker<<","<<ncontr<<" maxdepth="<<maxdepth
        <<" max lower bound used="<<maxlower<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    f = Path(td)/"last.cc"
    exe = Path(td)/"last"
    f.write_text(src)
    cc = shutil.which("c++") or shutil.which("g++")
    if cc:
        subprocess.run([cc,"-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
        subprocess.run([str(exe)],check=True,timeout=215)
    else:
        print("No compiler; last orbit not verified.",flush=True)

# Independent, cell-by-cell LR certificates and exact tight minors for
# the closest sampled examples. Words printed in ordinary left-to-right order.
def check_example(rows):
    n=len(rows)-1
    pts=[(x,k-x) for k in range(n+1) for x in range(k+1)]
    H={p:rows[sum(p)][p[0]] for p in pts}
    sides=[[(i,0) for i in range(n+1)],[(n-i,i) for i in range(n+1)],
           [(0,i) for i in range(n+1)]]
    lam,mu,nu=[[ (H[b]-H[a])//2 for a,b in zip(side,side[1:])] for side in sides]
    assert all(H[p]%2==0 for side in sides for p in side)
    cells=[(i,j) for i in range(n) for j in range(nu[i]-1,lam[i]-1,-1)]
    used=[0]*n
    T={}
    out=[]
    def visit(t):
        if t==len(cells):
            assert used==mu
            out.append("/".join("".join(str(T[i,j]) for j in range(lam[i],nu[i]))
                                for i in range(n)))
            return
        i,j=cells[t]
        for a in range(1,n+1):
            if (used[a-1]>=mu[a-1] or (a>1 and used[a-2]<=used[a-1])
                or a>T.get((i,j+1),n+1) or a<=T.get((i-1,j),0)):
                continue
            used[a-1]+=1;T[i,j]=a;visit(t+1);del T[i,j];used[a-1]-=1
    visit(0)
    interior=[(x,y) for x,y in pts if x*y and x+y<n]
    tight=[]; all_slacks=[]
    for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
        for x,y in pts:
            sites=[(x,y),(x+a,y+b),(x+c,y+d),(x+a+c,y+b+d)]
            if all(p in H for p in sites):
                terms=dict(zip(sites,(-1,1,1,-1)))
                s=sum(h*H[p] for p,h in terms.items());all_slacks.append(s)
                if s==0:tight.append([terms.get(p,0) for p in interior])
    assert min(all_slacks)>=0 and any(H[p]%2 for p in interior)
    A=sp.Matrix(tight)
    _,piv=A.T.rref()
    det=A[list(piv),:].det() if len(piv)==len(interior) else 0
    print("rank",n,"triple",(lam,mu,nu),"C(1)",len(out),"tableaux",out,
          "tight rhombi",len(tight),"tight rank",len(piv),
          "tight-row indices (0-based among tight rows)",piv,
          "determinant",det,flush=True)

check_example([[0],[12,6],[22,18,12],[32,28,24,18],[40,37,33,29,22],
               [46,45,42,38,32,22],[50,50,48,44,38,32,22],
               [54,54,52,50,44,38,32,22]])
check_example([[0],[12,8],[22,20,16],[32,30,28,24],[42,40,38,35,30],
               [48,48,46,44,39,34],[54,54,54,52,48,43,38],
               [60,60,60,60,56,52,47,40],[66,66,66,66,62,58,54,48,40]])
```

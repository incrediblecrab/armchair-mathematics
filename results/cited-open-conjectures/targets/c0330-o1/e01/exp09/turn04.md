```python
import shutil, subprocess, tempfile, time
from pathlib import Path

# Self-contained: regenerate the nine-vertex catalog in this run.
# For a required common s-clique let Q be its fringe part, h=|Q|+1.
# At most h distinct core masks may meet S=Q union the fringe endpoints.
# Their total incidences on S are <=2h (<=2h-1 for a cross repair).
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using W=uint64_t;
using U=unsigned;
int pc(W x){return __builtin_popcountll(x);}
int lb(W x){return __builtin_ctzll(x);}
using G=array<U,9>;
G B{};
int N,ord[9],dg[9];W best;
void canon(U todo,int k,W pre){
    if(!todo){best=max(best,pre);return;}
    if(pre<(best>>(N*(N-1)/2-k*(k-1)/2)))return;
    int md=-1;U a=0,code=0;
    for(U v=todo;v;v&=v-1){int i=lb(v);
        if(dg[i]>md){md=dg[i];a=0;}if(dg[i]==md)a|=1u<<i;}
    for(int j=0;j<k;j++){U w=a&B[ord[j]];code=2*code+(w!=0);if(w)a=w;}
    while(a){int i=lb(a);a&=a-1;ord[k]=i;
        for(U v=a;v;v&=v-1){int j=lb(v);
            if(!((B[i]^B[j])&~((1u<<i)|(1u<<j))))a&=~(1u<<j);}
        canon(todo^(1u<<i),k+1,(pre<<k)|code);}
}
G decode(W w,int k){
    G a{};for(int i=k-1;i>=1;i--)for(int j=i-1;j>=0;j--){
        if(w&1){a[i]|=1u<<j;a[j]|=1u<<i;}w>>=1;}return a;
}
vector<W> gen(){
    vector<W> prev{0};
    for(N=2;N<=9;N++){
        unordered_set<W> seen;
        for(W w:prev){G a=decode(w,N-1);
            for(U m=0;m<(1u<<(N-1));m++){int h=pc(m);bool ok=true;
                for(int i=0;i<N-1;i++)if(pc(a[i])+int(m>>i&1)<h){ok=false;break;}
                if(!ok)continue;
                B=a;B[N-1]=m;for(U v=m;v;v&=v-1)B[lb(v)]|=1u<<(N-1);
                for(int i=0;i<N;i++)dg[i]=pc(B[i]);
                best=0;canon((1u<<N)-1,0,0);seen.insert(best);
            }}
        prev.assign(seen.begin(),seen.end());
    }
    if(prev.size()!=274668)abort();
    sort(prev.begin(),prev.end(),[](W a,W b){return pc(a)!=pc(b)?pc(a)<pc(b):a<b;});
    return prev;
}
struct Opt{U q,S;int h;};
struct Cond{int x,y;vector<Opt> opts,good;};
vector<Cond> co;
int e,cap[9],d[9],leftover[9],order9[9],suffix[10],lx[36],ly[36],r[36],paircap[36];
long long cnt[8],all[8];W M[9],A[48],full;int n,L;
bool path(W p,W avail,int k){
    if(!k)return true;
    while(p){W v=p&-p;p-=v;if(path(A[lb(v)]&avail&~v,avail&~v,k-1))return true;}
    return false;
}
bool has(){
    for(int i=3;i<n;i++)for(int j=2;j<i;j++)for(int k=1;k<j;k++)for(int z=0;z<k;z++){
        W T=full^((W(1)<<i)|(W(1)<<j)|(W(1)<<k)|(W(1)<<z)),P=0;
        for(W v=T;v;v&=v-1){int x=lb(v);
            if(T&~(A[x]|(W(1)<<x))){P|=W(1)<<x;if(pc(P)>6)break;}}
        if(pc(P)>6)continue;
        W u=T&~P;while(pc(P)<6){W v=u&-u;P|=v;u-=v;}
        if(path(P,P,6))return true;
    }return false;
}
void test(int c){
    if(c<5)return;
    cnt[4]++;
    vector<U> rows;fill(M,M+9,0);
    for(int i=0;i<9;i++)for(int j=0;j<leftover[i];j++)rows.push_back(1u<<i);
    for(int k=0;k<36;k++)for(int j=0;j<r[k];j++)rows.push_back((1u<<lx[k])|(1u<<ly[k]));
    if((int)rows.size()!=c)abort();
    for(int j=0;j<c;j++)for(U v=rows[j];v;v&=v-1)M[lb(v)]|=W(1)<<j;
    for(auto &a:co){
        W pending=M[a.x];bool ok=false;
        if(a.y<0 && !pending)continue;
        for(auto o:a.good){W hit=0;
            for(U v=o.q;v;v&=v-1)hit|=M[lb(v)];
            if(pc(hit|M[a.x]|(a.y<0?0:M[a.y]))>o.h)continue;
            if(a.y>=0){ok=true;break;}
            pending&=hit;if(!pending){ok=true;break;}
        }if(!ok)return;
    }
    cnt[5]++;
    n=c+9;full=(W(1)<<n)-1;W core=(W(1)<<c)-1;
    for(int i=0;i<c;i++)A[i]=(core^(W(1)<<i))|(W(511^rows[i])<<c);
    for(int i=0;i<9;i++)A[c+i]=(core^M[i])|(W(B[i])<<c);
    if(has())return;cnt[6]++;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(A[i]>>j&1)){
        A[i]^=W(1)<<j;A[j]^=W(1)<<i;bool ok=has();A[i]^=W(1)<<j;A[j]^=W(1)<<i;
        if(!ok)return;
    }
    cnt[7]++;cout<<"WIN c,e,L "<<c<<" "<<e<<" "<<L<<" B";
    for(U a:B)cout<<" "<<a;cout<<" rows";for(U z:rows)cout<<" "<<z;cout<<endl;exit(0);
}
void pairs(int k,int c){
    if(c<5)return;
    while(k<36 && (!leftover[lx[k]]||!leftover[ly[k]]))k++;
    if(k==36){test(c);return;}
    int i=lx[k],j=ly[k],mx=min(leftover[i],leftover[j]);
    for(int v=0;v<=mx;v++){
        leftover[i]-=v;leftover[j]-=v;r[k]+=v;pairs(k+1,c-v);
        r[k]-=v;leftover[i]+=v;leftover[j]+=v;
    }
}
void leaf(int sum){
    cnt[2]++;L=sum;copy(d,d+9,leftover);int c=L;
    for(int k=0;k<36;k++){
        int i=lx[k],j=ly[k],v=max(0,d[i]+d[j]-paircap[k]);r[k]=v;
        leftover[i]-=v;leftover[j]-=v;c-=v;
        if(leftover[i]<0||leftover[j]<0)return;
    }
    if(c<5)return;
    for(auto &a:co){
        if(a.y<0 && !d[a.x])continue;
        a.good.clear();
        for(auto o:a.opts){
            int sumS=0;bool ok=true;
            for(U v=o.S;v;v&=v-1){int z=d[lb(v)];
                if(z>o.h){ok=false;break;}sumS+=z;}
            if(ok && sumS<=2*o.h-(a.y<0))a.good.push_back(o);
        }
        if(a.good.empty())return;
    }
    cnt[3]++;pairs(0,c);
}
void assign(int k,int sum){
    if(sum+suffix[k]<=e || sum+suffix[k]<5 || sum>29)return;
    if(k==9){leaf(sum);return;}
    int x=order9[k],mx=cap[x];
    for(int j=0;j<k;j++){int y=order9[j];
        if(!((B[x]^B[y])&~((1u<<x)|(1u<<y))))mx=min(mx,d[y]);}
    for(int z=max(0,e+1-sum-suffix[k+1]);z<=mx;z++){d[x]=z;assign(k+1,sum+z);}
}
void search(W graph){
    cnt[0]++;B=decode(graph,9);e=pc(graph);co.clear();
    int dmax=0;for(int D=1;D<=9;D++)if((D==1?9:(9-D)*D+2*D-1)>e)dmax=D;
    fill(cap,cap+9,dmax);fill(paircap,paircap+36,100);
    bool clique[512];clique[0]=true;
    for(U u=1;u<512;u++){U v=u&(u-1);clique[u]=clique[v]&&!(v&~B[lb(u)]);}
    auto add=[&](int i,int j,U z,int key){
        U base=(1u<<i)|(j<0?0u:(1u<<j));Cond a{i,j,{},{}};int mx=0;
        for(U q=z;;q=(q-1)&z){
            if(clique[q]){int h=pc(q)+1;a.opts.push_back({q,q|base,h});mx=max(mx,h);}
            if(!q)break;
        }
        co.push_back(move(a));cap[i]=min(cap[i],mx);
        if(j>=0){cap[j]=min(cap[j],mx);paircap[key]=mx;}
    };
    for(int i=0;i<9;i++)add(i,-1,B[i],0);
    for(int k=0;k<36;k++){int i=lx[k],j=ly[k];if(!(B[i]>>j&1))add(i,j,B[i]&B[j],k);}
    bool change=true;
    while(change){
        change=false;int total=0;for(int z:cap)total+=z;if(total<=e)return;
        for(auto &a:co){
            if(a.y<0&&!cap[a.x])continue;
            int lim=0;
            auto stop=remove_if(a.opts.begin(),a.opts.end(),[&](Opt o){
                int outside=total,inside=0;
                for(U v=o.S;v;v&=v-1){int z=cap[lb(v)];outside-=z;inside+=min(z,o.h);}
                if(outside+min(inside,2*o.h-(a.y<0))<=e)return true;
                lim=max(lim,o.h);return false;
            });
            a.opts.erase(stop,a.opts.end());
            if(!lim && a.y>=0)return;
            for(int i:{a.x,a.y})if(i>=0 && cap[i]>lim){total-=cap[i]-lim;cap[i]=lim;change=true;}
            if(total<=e)return;
            if(a.y>=0){int k=a.x*(a.x-1)/2+a.y;paircap[k]=min(paircap[k],lim);}
        }
    }
    cnt[1]++;
    for(int i=0;i<9;i++)order9[i]=i;
    sort(order9,order9+9,[](int i,int j){return cap[i]!=cap[j]?cap[i]>cap[j]:i<j;});
    for(int k=8;k>=0;k--)suffix[k]=suffix[k+1]+cap[order9[k]];
    assign(0,0);
}
int main(){
    int k=0;for(int i=0;i<9;i++)for(int j=0;j<i;j++){lx[k]=i;ly[k++]=j;}
    auto graphs=gen();cout<<"catalog "<<graphs.size()<<endl;
    int last=-1;
    auto output=[&](){if(last<0)return;cout<<last;for(int i=0;i<8;i++){all[i]+=cnt[i];cout<<" "<<cnt[i];}cout<<endl;};
    for(W w:graphs){int h=pc(w);if(h>28)break;
        if(h!=last){output();fill(cnt,cnt+8,0);last=h;}search(w);}
    output();cout<<"ALL";for(auto z:all)cout<<" "<<z;cout<<endl;
}
'''
print("e: B, B after caps, degree leaves, degrees after bounds, mask multisets,"
      " all common-clique tests, H-free, saturated", flush=True)
with tempfile.TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"search")
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    try:
        subprocess.run([exe],check=True,timeout=277)
    except subprocess.TimeoutExpired:
        print("cutoff; only printed bins are complete",flush=True)
```

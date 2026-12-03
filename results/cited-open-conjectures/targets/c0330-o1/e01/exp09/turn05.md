```python
import shutil, subprocess, tempfile
from pathlib import Path

# First enlargement not reducible by deleting independent twins:
# replace one of the nine fringe vertices by two adjacent true twins.
# Enumerate by expanded fringe edge count, with no preset upper bound on s.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using W=uint64_t; using U=unsigned; using G=array<U,9>;
int pc(W x){return __builtin_popcountll(x);}
int lb(W x){return __builtin_ctzll(x);}
G B{};int N,ord[9],dg[9];W best;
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
            for(U m=0;m<(1u<<(N-1));m++){
                int h=pc(m);bool ok=true;
                for(int i=0;i<N-1;i++)if(pc(a[i])+int(m>>i&1)<h){ok=false;break;}
                if(!ok)continue;
                B=a;B[N-1]=m;for(U v=m;v;v&=v-1)B[lb(v)]|=1u<<(N-1);
                for(int i=0;i<N;i++)dg[i]=pc(B[i]);
                best=0;canon((1u<<N)-1,0,0);seen.insert(best);
            }}
        prev.assign(seen.begin(),seen.end());
    }
    if(prev.size()!=274668)abort();
    return prev;
}
struct Opt{U q,S;int h;};
struct Cond{int x,y,key,no,ng;Opt op[512],good[512];};
Cond co[45];int nc,e,t,L,n,cap[9],d[9],leftover[9],idx[9],sx[10];
int lx[36],ly[36],r[36],paircap[36],pword[6];W M[9],A[56],full,center;
long long cnt[6],cumul[6];
int wt(int i){return 1+(t==i);}
bool path(W p,W avail,int k){
    if(k==6)return true;
    while(p){W v=p&-p;p-=v;pword[k]=lb(v);
        if(path(A[lb(v)]&avail&~v,avail&~v,k+1))return true;}
    return false;
}
bool has(){
    // Enumerate the five omitted vertices; all non-universal vertices
    // of the remaining s+6 have to be assigned to the path.
    W end=W(1)<<n,z=31;
    while(z<end){
        W T=full^z,P=0,u;
        for(W v=T;v;v&=v-1){int x=lb(v);
            if(T&~(A[x]|(W(1)<<x))){P|=W(1)<<x;if(pc(P)>6)break;}}
        if(pc(P)<=6){u=T&~P;
            while(pc(P)<6){W v=u&-u;P|=v;u-=v;}
            if(path(P,P,0)){center=T^P;return true;}}
        W lo=z&-z,hi=z+lo;z=hi|(((z^hi)>>2)/lo);
    }return false;
}
void test(int c){
    if(c<5)return;
    cnt[2]++;
    vector<U> rows;fill(M,M+9,0);
    for(int i=0;i<9;i++)for(int j=0;j<leftover[i];j++)rows.push_back(1u<<i);
    for(int k=0;k<36;k++)for(int j=0;j<r[k];j++)rows.push_back((1u<<lx[k])|(1u<<ly[k]));
    if((int)rows.size()!=c)abort();
    for(int i=0;i<c;i++)for(U v=rows[i];v;v&=v-1)M[lb(v)]|=W(1)<<i;
    for(int k=0;k<nc;k++){
        Cond&a=co[k];W pending=M[a.x];bool ok=false;
        if(a.y<0&&!pending)continue;
        for(int j=0;j<a.ng;j++){auto o=a.good[j];W hit=0;
            for(U v=o.q;v;v&=v-1)hit|=M[lb(v)];
            if(pc(hit|M[a.x]|(a.y<0?0:M[a.y]))>o.h)continue;
            if(a.y>=0){ok=true;break;}
            pending&=hit;if(!pending){ok=true;break;}
        }if(!ok)return;
    }
    cnt[3]++;
    n=c+10;full=(W(1)<<n)-1;W core=(W(1)<<c)-1;
    for(int i=0;i<c;i++){U miss=rows[i]|((rows[i]>>t&1)<<9);
        A[i]=(core^(W(1)<<i))|(W(1023^miss)<<c);}
    for(int i=0;i<9;i++){U b=B[i]|(U(i==t||((B[i]>>t)&1))<<9);
        A[c+i]=(core^M[i])|(W(b)<<c);}
    A[c+9]=(core^M[t])|(W(B[t]|(1u<<t))<<c);
    if(has())return;cnt[4]++;
    vector<array<W,9>> cert;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(A[i]>>j&1)){
        A[i]^=W(1)<<j;A[j]^=W(1)<<i;
        bool ok=has();A[i]^=W(1)<<j;A[j]^=W(1)<<i;
        if(!ok)return;
        array<W,9>a{W(i),W(j),center};for(int u=0;u<6;u++)a[u+3]=pword[u];
        cert.push_back(a);
    }
    cnt[5]++;cout<<"WIN c,t,e,L "<<c<<" "<<t<<" "<<e<<" "<<L<<" B";
    for(U a:B)cout<<" "<<a;cout<<" rows";for(U z:rows)cout<<" "<<z;cout<<endl;
    for(auto a:cert){cout<<"repair,endpoints/centerMask/path";for(W v:a)cout<<" "<<v;cout<<endl;}
    exit(0);
}
void pairs(int k,int c){
    if(c<5)return;
    while(k<36&&(!leftover[lx[k]]||!leftover[ly[k]]))k++;
    if(k==36){test(c);return;}
    int i=lx[k],j=ly[k],mx=min(leftover[i],leftover[j]);
    for(int v=0;v<=mx;v++){leftover[i]-=v;leftover[j]-=v;r[k]+=v;
        pairs(k+1,c-v);r[k]-=v;leftover[i]+=v;leftover[j]+=v;}
}
void leaf(int sum){
    L=sum;int c=L-d[t];if(c<5)return;copy(d,d+9,leftover);
    for(int k=0;k<36;k++){
        int i=lx[k],j=ly[k],v=max(0,d[i]+d[j]-paircap[k]);r[k]=v;
        leftover[i]-=v;leftover[j]-=v;c-=v;if(leftover[i]<0||leftover[j]<0)return;
    }
    if(c<5)return;
    for(int k=0;k<nc;k++){Cond&a=co[k];
        if(a.y<0&&!d[a.x])continue;a.ng=0;
        for(int j=0;j<a.no;j++){auto o=a.op[j];int sumS=0;bool ok=true;
            for(U v=o.S;v;v&=v-1){int z=d[lb(v)];if(z>o.h){ok=false;break;}sumS+=z;}
            if(ok&&sumS<=2*o.h-(a.y<0))a.good[a.ng++]=o;
        }if(!a.ng)return;
    }
    pairs(0,c);
}
void assign(int k,int sum){
    if(sum+sx[k]<=e || sum>41)return;
    if(k==9){leaf(sum);return;}
    int i=idx[k],mx=cap[i],w=wt(i);
    for(int j=0;j<k;j++){int y=idx[j];
        if(i!=t&&y!=t&&!((B[i]^B[y])&~((1u<<i)|(1u<<y))))mx=min(mx,d[y]);}
    for(int v=max(0,(e+1-sum-sx[k+1]+w-1)/w);v<=mx;v++){d[i]=v;assign(k+1,sum+w*v);}
}
void search(){
    cnt[0]++;int dmax=0;
    for(int D=1;D<=10;D++)if((D==1?10:(13-D)*D-1)>e)dmax=D;
    fill(cap,cap+9,dmax);fill(paircap,paircap+36,100);nc=0;
    bool clique[512];clique[0]=true;
    for(U z=1;z<512;z++){U w=z&(z-1);clique[z]=clique[w]&&!(w&~B[lb(z)]);}
    auto add=[&](int i,int j,U z,int key){
        Cond&a=co[nc++];a.x=i;a.y=j;a.key=key;a.no=0;
        U base=(1u<<i)|(j<0?0u:(1u<<j));int mx=0;
        for(U q=z;;q=(q-1)&z){if(clique[q]){
            int h=1+pc(q)+int(q>>t&1);a.op[a.no++]={q,q|base,h};mx=max(mx,h);}
            if(!q)break;}
        cap[i]=min(cap[i],mx);if(j>=0){cap[j]=min(cap[j],mx);paircap[key]=mx;}
    };
    for(int i=0;i<9;i++)add(i,-1,B[i],0);
    for(int k=0;k<36;k++){int i=lx[k],j=ly[k];if(!(B[i]>>j&1))add(i,j,B[i]&B[j],k);}
    bool change=true;
    while(change){
        change=false;int all=0;for(int i=0;i<9;i++)all+=wt(i)*cap[i];if(all<=e)return;
        for(int k=0;k<nc;k++){Cond&a=co[k];if(a.y<0&&!cap[a.x])continue;
            int lim=0,num=0;
            for(int j=0;j<a.no;j++){auto o=a.op[j];int out=all,in=0;
                for(U v=o.S;v;v&=v-1){int i=lb(v);out-=wt(i)*cap[i];in+=wt(i)*min(o.h,cap[i]);}
                int bound=2*o.h-(a.y<0)+((o.S>>t&1)?min(cap[t],o.h):0);
                if(out+min(in,bound)<=e)continue;
                a.op[num++]=o;lim=max(lim,o.h);
            }
            a.no=num;if(!lim&&a.y>=0)return;
            for(int i:{a.x,a.y})if(i>=0&&cap[i]>lim){
                all-=wt(i)*(cap[i]-lim);cap[i]=lim;change=true;}
            if(all<=e)return;
            if(a.y>=0)paircap[a.key]=min(paircap[a.key],lim);
        }
    }
    cnt[1]++;
    for(int i=0;i<9;i++)idx[i]=i;
    sort(idx,idx+9,[](int i,int j){return cap[i]*wt(i)!=cap[j]*wt(j)?
        cap[i]*wt(i)>cap[j]*wt(j):i<j;});
    for(int k=8;k>=0;k--)sx[k]=sx[k+1]+wt(idx[k])*cap[idx[k]];
    assign(0,0);
}
int main(){
    int k=0;for(int i=0;i<9;i++)for(int j=0;j<i;j++){lx[k]=i;ly[k++]=j;}
    auto graphs=gen();vector<W> bins[46];
    for(W w:graphs){B=decode(w,9);
        for(t=0;t<9;t++){bool duplicate=false;
            for(int j=0;j<t;j++)if(!((B[t]^B[j])&~((1u<<t)|(1u<<j))))duplicate=true;
            if(!duplicate)bins[pc(w)+pc(B[t])+1].push_back((w<<4)|t);
        }}
    cout<<"base catalog "<<graphs.size()<<endl;
    for(e=1;e<=40;e++){
        fill(cnt,cnt+6,0);
        for(W a:bins[e]){t=a&15;B=decode(a>>4,9);search();}
        cout<<"expanded fringe edges "<<e;
        for(int j=0;j<6;j++){cumul[j]+=cnt[j];cout<<" "<<cnt[j];}cout<<endl;
    }
    cout<<"ALL";for(auto a:cumul)cout<<" "<<a;cout<<endl;
}
'''
print("columns: marked skeletons, after caps, mask multisets, common-clique pass,"
      " H-free among those, saturated", flush=True)
with tempfile.TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"twins")
    subprocess.run([shutil.which("c++") or "g++", "-O3", "-std=c++17",
                    "-x", "c++", "-", "-o", exe], input=src, text=True, check=True)
    try:
        subprocess.run([exe], check=True, timeout=276)
    except subprocess.TimeoutExpired:
        print("cutoff; only printed bins are complete", flush=True)
```

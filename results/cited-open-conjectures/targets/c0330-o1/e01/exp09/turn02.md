```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="p6-nine-"))
print("workspace", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;
using W=uint64_t;
int pc(W x){return __builtin_popcountll(x);}
int lb(W x){return __builtin_ctzll(x);}
using Graph=array<U,9>;
Graph b{};
int N,ordr[9],deg[9]; W best;
void canon(U todo,int depth,W prefix){
    if(!todo){best=max(best,prefix);return;}
    int remaining=N*(N-1)/2-depth*(depth-1)/2;
    if(prefix<(best>>remaining))return;
    int md=-1; U choices=0;
    for(U v=todo;v;v&=v-1){int i=lb(v);
        if(deg[i]>md){md=deg[i];choices=0;}
        if(deg[i]==md)choices|=1u<<i;
    }
    U code=0;
    for(int j=0;j<depth;j++){
        U z=choices&b[ordr[j]];
        code=2*code+(z!=0);
        if(z)choices=z;
    }
    while(choices){
        int i=lb(choices);choices&=choices-1;ordr[depth]=i;
        for(U v=choices;v;v&=v-1){int j=lb(v);
            if(!((b[i]^b[j])&~((1u<<i)|(1u<<j))))choices&=~(1u<<j);
        }
        canon(todo^(1u<<i),depth+1,(prefix<<depth)|code);
    }
}
Graph decode(W w,int k){
    Graph g{};
    for(int i=k-1;i>=1;i--)for(int j=i-1;j>=0;j--){
        if(w&1){g[i]|=1u<<j;g[j]|=1u<<i;}w>>=1;
    }
    return g;
}
void gen(const char* fn){
    vector<W> prev{0};
    for(N=2;N<=9;N++){
        unordered_set<W> seen;
        for(W w:prev){
            Graph a=decode(w,N-1);
            for(U m=0;m<(1u<<(N-1));m++){
                int d=pc(m);bool ok=true;
                for(int i=0;i<N-1;i++)if(pc(a[i])+int((m>>i)&1)<d){ok=false;break;}
                if(!ok)continue;
                b=a;b[N-1]=m;
                for(U z=m;z;z&=z-1)b[lb(z)]|=1u<<(N-1);
                for(int i=0;i<N;i++)deg[i]=pc(b[i]);
                best=0;canon((1u<<N)-1,0,0);seen.insert(best);
            }
        }
        prev.assign(seen.begin(),seen.end());
        cout<<"unlabeled "<<N<<" "<<prev.size()<<endl;
    }
    if(prev.size()!=274668)abort();
    sort(prev.begin(),prev.end(),[](W a,W b){return pc(a)!=pc(b)?pc(a)<pc(b):a<b;});
    ofstream out(fn,ios::binary);out.write((char*)prev.data(),prev.size()*sizeof(W));
}
struct Cond{int x,y;U base;vector<U> opts;};
vector<Cond> cond;
vector<U> cl[512];
int omega[512],cap[9],d[9],order9[9],suffix[10],remn[9],rr[9][9],L,e,Cmax,Emin,Emax;
int xs[36],ys[36],lowp[9][9];
vector<U> good[45];
long long st[8],byc[64][3];
W M[9],A[64],full; int n,c;
bool path(W choices,W unused,int left){
    if(!left)return true;
    while(choices){W v=choices&-choices;choices-=v;
        if(path(A[lb(v)]&unused&~v,unused&~v,left-1))return true;
    }return false;
}
// Exactly four vertices are omitted. Every non-universal vertex remaining
// must be in the path part. Fill it to six with interchangeable universal vertices.
bool has(){
    for(int i=3;i<n;i++)for(int j=2;j<i;j++)for(int k=1;k<j;k++)for(int l=0;l<k;l++){
        W T=full^((W(1)<<i)|(W(1)<<j)|(W(1)<<k)|(W(1)<<l)),P=0;
        int h=0;
        for(W v=T;v;v&=v-1){
            int x=lb(v);
            if(T&~(A[x]|(W(1)<<x))){P|=W(1)<<x;if(++h>6)break;}
        }
        if(h>6)continue;
        W u=T&~P;
        while(h++<6){W v=u&-u;P|=v;u-=v;}
        if(path(P,P,6))return true;
    }return false;
}
bool repaired(int i,int j){
    A[i]^=W(1)<<j;A[j]^=W(1)<<i;bool ans=has();
    A[i]^=W(1)<<j;A[j]^=W(1)<<i;return ans;
}
void test(int nc){
    c=nc;st[4]++;
    vector<U> rows;
    for(int i=0;i<9;i++){
        for(int z=0;z<remn[i];z++)rows.push_back(1u<<i);
        for(int j=0;j<i;j++)for(int z=0;z<rr[i][j];z++)rows.push_back((1u<<i)|(1u<<j));
    }
    if((int)rows.size()!=c)abort();
    fill(M,M+9,0);
    for(int j=0;j<c;j++)for(U v=rows[j];v;v&=v-1)M[lb(v)]|=W(1)<<j;
    for(int z=0;z<(int)cond.size();z++){
        auto &a=cond[z];if(a.y<0 && !d[a.x])continue;
        W pending=M[a.x];bool ok=false;
        for(U q:good[z]){
            W u=0,hit=0;
            for(U v=q;v;v&=v-1)hit|=M[lb(v)];
            u=hit|M[a.x]|(a.y<0?0:M[a.y]);
            if(pc(u)>pc(q)+1)continue;
            if(a.y>=0){ok=true;break;}
            pending&=hit;
            if(!pending){ok=true;break;}
        }
        if(!ok)return;
    }
    st[5]++;byc[c][0]++;
    n=c+9;full=(W(1)<<n)-1;W core=(W(1)<<c)-1;
    for(int j=0;j<c;j++)A[j]=(core^(W(1)<<j))|(W(511^rows[j])<<c);
    for(int x=0;x<9;x++)A[c+x]=(core^M[x])|(W(b[x])<<c);
    if(has())return;
    st[6]++;byc[c][1]++;
    for(int x=0;x<9;x++)for(W v=M[x];v;v&=v-1)if(!repaired(c+x,lb(v)))return;
    for(int x=0;x<9;x++)for(int y=0;y<x;y++)if(!(b[x]>>y&1)&&!repaired(c+x,c+y))return;
    st[7]++;byc[c][2]++;
    cout<<"WIN s="<<c-1<<" e="<<e<<" L="<<L<<" B";for(U z:b)cout<<" "<<z;
    cout<<" rows";for(U z:rows)cout<<" "<<z;cout<<endl;
    exit(0);
}
void pairup(int k,int cc){
    if(cc<5)return;
    if(cc>Cmax){
        int r=0;for(int z:remn)r+=z;
        if(cc-r/2>Cmax)return;
    }
    while(k<36 && (!remn[xs[k]]||!remn[ys[k]]))k++;
    if(k==36){if(cc<=Cmax)test(cc);return;}
    int i=xs[k],j=ys[k],mx=min(remn[i],remn[j]);
    for(int h=0;h<=mx;h++){
        rr[i][j]+=h;remn[i]-=h;remn[j]-=h;
        pairup(k+1,cc-h);
        rr[i][j]-=h;remn[i]+=h;remn[j]+=h;
    }
}
void degreeleaf(int total){
    st[2]++;L=total;
    copy(d,d+9,remn);
    int cc=L;
    for(int k=0;k<36;k++){
        int i=xs[k],j=ys[k],h=max(0,d[i]+d[j]-lowp[i][j]);
        rr[i][j]=h;remn[i]-=h;remn[j]-=h;cc-=h;
        if(remn[i]<0||remn[j]<0)return;
    }
    if(cc<5)return;
    for(int z=0;z<(int)cond.size();z++){
        auto &a=cond[z];good[z].clear();
        if(a.y<0 && !d[a.x])continue;
        for(U q:a.opts){
            int bound=1+pc(q),sum=0;bool ok=true;
            for(U v=q|a.base;v;v&=v-1){int h=d[lb(v)];
                if(h>bound){ok=false;break;}sum+=h;
            }
            if(ok && sum<=2*bound-(a.y<0))good[z].push_back(q);
        }
        if(good[z].empty())return;
    }
    st[3]++;pairup(0,cc);
}
void degrees(int k,int used){
    if(used+suffix[k]<=e || used+suffix[k]<5 || used>2*Cmax)return;
    if(k==9){degreeleaf(used);return;}
    int i=order9[k],top=min(cap[i],2*Cmax-used);
    // For true or false fringe twins it suffices to keep descending degrees.
    for(int l=0;l<k;l++){
        int j=order9[l];if(!((b[i]^b[j])&~((1u<<i)|(1u<<j))))top=min(top,d[j]);
    }
    for(int v=max(0,e+1-used-suffix[k+1]);v<=top;v++){d[i]=v;degrees(k+1,used+v);}
}
void search(W graph){
    b=decode(graph,9);e=pc(graph);st[0]++;
    // Compute clique numbers for all masks actually needed.
    for(int z=0;z<512;z++){cl[z].clear();omega[z]=0;}
    bool isc[512];isc[0]=true;
    for(U z=1;z<512;z++){U w=z&(z-1);isc[z]=isc[w]&&!(w&~b[lb(z)]);}
    cond.clear();
    auto add=[&](int i,int j,U z){
        if(cl[z].empty()){
            for(U q=z;;q=(q-1)&z){
                if(isc[q]){cl[z].push_back(q);omega[z]=max(omega[z],pc(q));}
                if(!q)break;
            }
        }
        cond.push_back({i,j,(1u<<i)|(j<0?0u:(1u<<j)),cl[z]});
        return 1+omega[z];
    };
    for(int i=0;i<9;i++)cap[i]=min(Cmax,add(i,-1,b[i]));
    for(int k=0;k<36;k++){
        int i=xs[k],j=ys[k];lowp[i][j]=100;
        if(b[i]>>j&1)continue;
        int h=add(i,j,b[i]&b[j]);lowp[i][j]=h;
        cap[i]=min(cap[i],h);cap[j]=min(cap[j],h);
    }
    for(int i=0;i<9;i++)order9[i]=i;
    sort(order9,order9+9,[](int i,int j){return cap[i]!=cap[j]?cap[i]>cap[j]:i<j;});
    for(int k=8;k>=0;k--)suffix[k]=suffix[k+1]+cap[order9[k]];
    if(suffix[0]<=e)return;
    st[1]++;degrees(0,0);
}
int main(int argc,char**argv){
    if(argc==2){gen(argv[1]);return 0;}
    Cmax=atoi(argv[2]);Emin=atoi(argv[3]);Emax=atoi(argv[4]);
    int k=0;for(int i=0;i<9;i++)for(int j=0;j<i;j++){xs[k]=i;ys[k++]=j;}
    ifstream in(argv[1],ios::binary);W graph;int last=-1;
    auto output=[&](){if(last<0)return;cout<<"e="<<last;for(auto v:st)cout<<" "<<v;cout<<endl;};
    while(in.read((char*)&graph,sizeof(graph))){
        int w=pc(graph);if(w<Emin || w>Emax || w>=2*Cmax)continue;
        if(w!=last){output();fill(st,st+8,0);last=w;}
        search(graph);
    }
    output();
    for(int j=5;j<=Cmax;j++)cout<<"s="<<j-1<<" local/free/sat "<<byc[j][0]<<" "<<byc[j][1]<<" "<<byc[j][2]<<endl;
}
'''
cpp, exe, db = (work / v for v in ("nine.cpp","nine","graphs.bin"))
cpp.write_text(src)
subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
t=time.monotonic()
subprocess.run([str(exe),str(db)],check=True,timeout=140)
print("columns: B, sum(cap)>e, degree leaves, degrees after pair/clique bounds,"
      " mask multisets before exact local tests, full local pass, H-free, saturated",
      flush=True)
try:
    subprocess.run([str(exe),str(db),"9","0","17"],check=True,
                   timeout=max(1,270-int(time.monotonic()-t)))
except subprocess.TimeoutExpired:
    print("search cutoff; only completed edge bins count",flush=True)
```

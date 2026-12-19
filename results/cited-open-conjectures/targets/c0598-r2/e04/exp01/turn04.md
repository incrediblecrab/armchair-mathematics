```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
using namespace std;
using M=unsigned;
using G=array<M,16>;
int bc(M x){return __builtin_popcount(x);}
int lo(M x){return __builtin_ctz(x);}
M b(int i){return 1u<<i;}
#define EACH(i,m) for(M _##i=(m);_##i;_##i&=_##i-1) for(int i=lo(_##i),z##i=1;z##i;z##i=0)
bool path(const G&H,int v,M av,int rem){
    M a=H[v]&av;if(rem==1)return a;
    EACH(w,a)if(path(H,w,av&~(H[v]|b(w)),rem-1))return true;
    return false;
}
bool bad(const G&H,int z){
    M old=b(z)-1;
    if(path(H,z,old,5))return true;
    EACH(w,H[z]){
        M av=old&~(H[w]|b(w));
        if(path(H,z,av,4))return true;
        EACH(v,H[w]&old&~H[z])if(path(H,z,av&~(H[v]|b(v)),3))return true;
    }
    return false;
}
G add(G H,int n,M A){EACH(i,A)H[i]|=b(n);H[n]=A;return H;}
int game(const G&H,int n,int r){
    M U=b(r)-1,D[16],S[16][16],E[16][16],B[16][16],T[16][16];
    for(int i=0;i<n;i++)D[i]=H[i]|b(i);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(!(E[i][j]=S[i][j]=U&~(D[i]|D[j])))return 1;
    for(int t=2;;t++){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            M h=0;EACH(v,E[i][j])h|=D[v];B[i][j]=B[j][i]=h&U;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            M h=U;EACH(v,D[i])h&=B[v][j];T[i][j]=h;
        }
        bool ch=false;
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            M h=S[i][j];EACH(v,D[j])h&=T[i][v];
            if(!h)return t;
            ch|=h!=E[i][j];E[i][j]=E[j][i]=h;
        }
        if(!ch)return 0;
    }
}
G P{};
int pm[120][1024],base[4],K,cap,mode,seconds;
bool okpair[1024][1024][2];
vector<int> choices,entr;
long long mults=0,graphs=0,hard=0,live=0,foldok=0;
map<int,long long> turns;
chrono::steady_clock::time_point start;
bool stopped=false;
void summary(){
    printf("n=%d cap=%d mode=%s %s base_multisets=%lld connected_P6free_rooted_graphs=%lld two_resistant=%lld with_resistant_entrance=%lld not_eliminated_by_fold_coverage=%lld\n",
        K+10,cap,mode?"individually_projectable":"unrestricted",stopped?"PARTIAL":"EXHAUSTED",mults,graphs,hard,live,foldok);
    printf("single-entrance outcomes (0=evasion):");for(auto [t,c]:turns)printf(" %d:%lld",t,c);puts("");fflush(stdout);
}
void screen(const G&H){
    int n=K+10;++graphs;
    if(game(H,n,n))return;
    ++hard;
    M avail=0;for(int i=0;i<n;i++)if(bc(H[i])<cap)avail|=b(i);
    vector<M> surviving;
    for(int a:entr){
        if(a&~avail)continue;
        for(M tail=0;tail<b(K);tail++){
            M A=a|(tail<<10);
            if(!A||(A&~avail)||bc(A)>=cap)continue;
            G J=add(H,n,A);
            if(path(J,n,b(n)-1,4)||bad(J,n))continue;
            int t=game(J,n+1,n);turns[t]++;
            if(!t)surviving.push_back(A);
        }
    }
    if(surviving.empty())return;
    ++live;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(i!=j && !(H[i]&~(H[j]|b(j)))){
            bool split=false;for(M A:surviving)if((A&b(i))&&!(A&b(j))){split=true;break;}
            if(!split)return;
        }
    if(++foldok<=5){
        printf("survivor row masks:");for(int i=0;i<n;i++)printf(" %x",H[i]);
        printf("; resistant types:");for(M A:surviving)printf(" %x",A);puts("");fflush(stdout);
    }
}
int edgebit(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
void layout(){
    ++mults;
    if((mults&255)==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds){stopped=true;return;}
    vector<array<int,4>> aut;
    array<int,4>s{0,1,2,3};
    do{
        bool ok=false;
        for(int p=0;p<120&&!ok;p++){
            ok=true;for(int i=0;i<K&&ok;i++)ok=pm[p][base[i]]==base[s[i]];
        }
        if(ok)aut.push_back(s);
    }while(next_permutation(s.begin(),s.begin()+K));
    int L=K*(K-1)/2;
    for(int e=0;e<(1<<L);e++){
        bool ok=true;
        for(int j=1;j<K&&ok;j++)for(int i=0;i<j&&ok;i++)
            ok=okpair[base[i]][base[j]][(e>>edgebit(i,j))&1];
        if(!ok)continue;
        for(auto& q:aut){
            int h=0;
            for(int j=1;j<K;j++)for(int i=0;i<j;i++)
                if(e&b(edgebit(i,j)))h|=b(edgebit(q[i],q[j]));
            if(h<e){ok=false;break;}
        }
        if(!ok)continue;
        G H=P;
        for(int j=0;j<K&&ok;j++){
            M A=base[j];for(int i=0;i<j;i++)if(e&b(edgebit(i,j)))A|=b(10+i);
            H=add(H,10+j,A);
            if(bc(A)>cap||bad(H,10+j))ok=false;
            EACH(i,A)if(bc(H[i])>cap)ok=false;
        }
        if(!ok)continue;
        M reached=1023,prev=0;
        while(reached!=prev){prev=reached;EACH(v,prev)reached|=H[v];}
        if(reached!=b(10+K)-1)continue;
        screen(H);
    }
}
void grow(int k,int idx){
    if(k==K){layout();return;}
    for(int h=idx;h<(int)choices.size()&&!stopped;h++){
        int a=choices[h];base[k]=a;
        bool ok=true;
        for(int i=0;i<k&&ok;i++)ok=okpair[a][base[i]][0]||okpair[a][base[i]][1];
        if(!ok)continue;
        if(k+1>cap-3){
            for(int i=0;i<10&&ok;i++){
                int d=3;for(int j=0;j<=k;j++)d+=bool(base[j]&b(i));ok=d<=cap;
            }
        }
        if(!ok)continue;
        for(int p=0;p<120&&ok;p++){
            array<int,4> v{};
            for(int j=0;j<=k;j++)v[j]=pm[p][base[j]];
            sort(v.begin(),v.begin()+k+1);
            ok=!lexicographical_compare(v.begin(),v.begin()+k+1,base,base+k+1);
        }
        if(ok)grow(k+1,h);
    }
}
int main(int argc,char**argv){
    K=atoi(argv[1]);cap=atoi(argv[2]);mode=atoi(argv[3]);seconds=atoi(argv[4]);
    int pairid[5][5],label[10],cnt=0;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){pairid[i][j]=pairid[j][i]=cnt;label[cnt++]=b(i)|b(j);}
    for(int i=0;i<10;i++)for(int j=0;j<10;j++)if(!(label[i]&label[j]))P[i]|=b(j);
    array<int,5> s{0,1,2,3,4};int p=0;
    do{
        for(int a=1;a<1024;a++){
            int v=lo(a),u=lo(label[v]),w=lo(label[v]^b(u));
            pm[p][a]=pm[p][a&(a-1)]|b(pairid[s[u]][s[w]]);
        }
        ++p;
    }while(next_permutation(s.begin(),s.end()));
    for(int a=0;a<1024;a++){
        G J=add(P,10,a);
        if(bc(a)>cap||bad(J,10))continue;
        if(bc(a)<cap&&!path(J,10,1023,4))entr.push_back(a);
        bool project=false;for(int i=0;i<10;i++)if(!(a&~(P[i]|b(i))))project=true;
        if(!mode||project)choices.push_back(a);
    }
    for(int a:choices)for(int c:choices)if(a<=c)for(int e=0;e<=1;e++){
        G J=add(add(P,10,a),11,c|(e<<10));
        okpair[a][c][e]=okpair[c][a][e]=!bad(J,11)&&bc(c)+e<=cap&&bc(a)+e<=cap;
    }
    start=chrono::steady_clock::now();grow(0,0);summary();
}
'''
with tempfile.TemporaryDirectory(prefix="guard22-") as t:
    p=Path(t)
    (p/"root.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"root.cpp"),"-o",str(p/"root")],check=True)
    import time
    until=time.monotonic()+278
    print("Disconnected degree-7 case: isolate neighborhoods contained in N[g]:",
          sum((a & ~127)==0 for a in range(128)),"of 128; every one folds to g.",flush=True)
    for k,cap,mode,budget in [(4,7,1,45),(3,8,1,25),(3,8,0,85),(4,7,0,260)]:
        sec=min(budget,int(until-time.monotonic())-3)
        if sec<2:break
        try:
            subprocess.run([str(p/"root"),str(k),str(cap),str(mode),str(sec)],timeout=sec+3,check=True)
        except subprocess.TimeoutExpired:
            print("Wall limit in",k,cap,mode,flush=True)
```

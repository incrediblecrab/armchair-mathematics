```python
import base64, hashlib, shutil, subprocess, tempfile, time, zlib
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t; using L=uint64_t; using B=unsigned char;
using Clock=chrono::steady_clock;
int pc(L x){return __builtin_popcountll(x);}
int ix(L x){return __builtin_ctzll(x);}
U b(int i){return U(1)<<i;}
L l(int i){return L(1)<<i;}
struct G{array<U,17>a{};};
void edge(G&g,int x,int y){g.a[x]|=b(y);g.a[y]|=b(x);}
void del(G&g,int x,int y){g.a[x]^=b(y);g.a[y]^=b(x);}

string canon(const G&g,int n,int& aut){
    int d[17],mx=0,flags[180][3],nf=0,rank=-1;
    for(int i=0;i<n;i++)mx=max(mx,d[i]=pc(g.a[i]));
    for(int x=0;x<n;x++)if(d[x]==mx)
      for(U Y=g.a[x];Y;Y&=Y-1){
        int y=ix(Y);
        for(U Z=g.a[x]&g.a[y];Z;Z&=Z-1){
            int z=ix(Z),r=32*d[y]+d[z];
            if(r>rank){rank=r;nf=0;}
            if(r==rank){flags[nf][0]=x;flags[nf][1]=y;flags[nf++][2]=z;}
        }
      }
    char best[120];int len=7*n-12;
    for(int k=0;k<nf;k++){
        int id[17],ord[17],base[17],prev[17];
        int x=flags[k][0];fill(id,id+n,-1);id[x]=0;ord[0]=x;
        base[x]=flags[k][1];prev[x]=flags[k][2];
        char code[120];int t=0,seen=1;
        for(int i=0;i<seen;i++){
            int u=ord[i],v=base[u],p=prev[u];
            code[t++]=d[u];
            do{
                int q=ix((g.a[u]&g.a[v])^b(p));
                if(id[v]<0){id[v]=seen;ord[seen++]=v;base[v]=u;prev[v]=q;}
                code[t++]=id[v];p=v;v=q;
            }while(v!=base[u]);
        }
        assert(t==len && seen==n);
        int c=k?memcmp(code,best,len):-1;
        if(c<0){memcpy(best,code,len);aut=1;}else if(!c)aut++;
    }
    return string(best,len);
}
struct Dual{B a[30][3];};
Dual dual(const G&g){
    Dual D{};int own[17][17],deg[30]{},nf=0;
    memset(own,-1,sizeof(own));
    for(int x=0;x<17;x++)for(int y=x+1;y<17;y++)if(g.a[x]&b(y))
      for(int z=y+1;z<17;z++)if(g.a[x]&g.a[y]&b(z)){
        int f=nf++;assert(f<30);
        for(auto e:{pair<int,int>{x,y},{x,z},{y,z}}){
            int&h=own[e.first][e.second];
            if(h<0)h=f;
            else{assert(deg[h]<3 && deg[f]<3);D.a[h][deg[h]++]=f;D.a[f][deg[f]++]=h;}
        }
      }
    assert(nf==30);for(int x:deg)assert(x==3);
    return D;
}
vector<Dual> generate(){
    G oct;for(int x=0;x<6;x++)for(int y=x+1;y<6;y++)if(x/2!=y/2)edge(oct,x,y);
    vector<G> cur{oct};vector<Dual> out;out.reserve(158428);
    for(int n=6;n<17;n++){
        vector<G> next;unordered_set<string> seen;seen.reserve(6*cur.size()+1);
        long long rooted=0;
        for(const G&g:cur)for(int u=0;u<n;u++){
            int ring[17],d=pc(g.a[u]),v=ix(g.a[u]),p=ix(g.a[u]&g.a[v]);
            for(int i=0;i<d;i++){ring[i]=v;int q=ix((g.a[u]&g.a[v])^b(p));p=v;v=q;}
            assert(v==ring[0]);
            for(int i=0;i<d;i++)for(int j=i+2;j<d;j++){
                if(i==0 && j==d-1)continue;
                G h=g;edge(h,n,u);edge(h,n,ring[i]);edge(h,n,ring[j]);
                for(int s=i+1;s<j;s++){del(h,u,ring[s]);edge(h,n,ring[s]);}
                int aut=0;
                if(seen.emplace(canon(h,n+1,aut)).second){
                    int flags=4*(3*(n+1)-6);assert(aut>0 && flags%aut==0);
                    rooted+=flags/aut;
                    if(n==16)out.push_back(dual(h));else next.push_back(h);
                }
            }
        }
        printf("n=%d unrooted=%zu rooted_flags=%lld\n",n+1,seen.size(),rooted);fflush(stdout);
        cur.swap(next);
    }
    return out;
}

struct Target{
    int m=0;B mask[56];L rel[2][56]{},tab[2][7][256]{},all;
    void init(int type){
        if(type==0){
            int cycle[5]={7,56,193,14,112};
            for(int x:cycle)mask[m++]=x;
        }else if(type==1){
            for(int i=0;i<32;i++)if(pc(i)==2)
                mask[m++]=i|((i&1)?32:(i&2)?64:128);
        }else if(type==2){
            for(int i=0;i<8;i++)mask[m++]=((7<<i)|(7>>(8-i)))&255;
        }else{
            for(int i=0;i<256;i++)if(pc(i)==3)mask[m++]=i;
        }
        all=l(m)-1;
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)
            if(!(mask[i]&mask[j]))rel[0][i]|=l(j);
        for(int i=0;i<m;i++)for(L t=rel[0][i];t;t&=t-1)
            rel[1][i]|=rel[0][ix(t)];
        for(int r=0;r<2;r++)for(int h=0;8*h<m;h++)for(int s=1;s<256;s++){
            int i=8*h+ix(s);
            tab[r][h][s]=tab[r][h][s&(s-1)]|(i<m?rel[r][i]:0);
        }
    }
    L support(int r,L d)const{
        if(!(d&(d-1)))return rel[r][ix(d)];
        if(m<=8)return tab[r][0][d];
        if(m==10)return tab[r][0][d&255]|tab[r][1][d>>8];
        L z=0;
        for(int h=0;d && z!=all;h++,d>>=8)z|=tab[r][h][d&255];
        return z;
    }
} targets[4];
B sol[30];const Dual* graph;
U nbr[2][30],seed;
U rnd(){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
L dom[30];pair<int,L> trail[1800];int nt,budget;
const Target*T;
bool restrict_to(int v,L d,U&q){
    L e=dom[v]&d;if(!e)return false;
    if(e!=dom[v]){assert(nt<1800);trail[nt++]={v,dom[v]};dom[v]=e;q|=b(v);}
    return true;
}
bool propagate(U q){
    while(q){
        int v=ix(q);q&=q-1;
        for(int r=0;r<2;r++){
            L s=T->support(r,dom[v]);if(s==T->all)continue;
            for(U t=nbr[r][v];t;t&=t-1)if(!restrict_to(ix(t),s,q))return false;
        }
    }
    return true;
}
bool dfs(){
    if(--budget<0)return false;
    U free=0;for(int i=0;i<30;i++)if(dom[i]&(dom[i]-1))free|=b(i);
    if(!free){
        for(int i=0;i<30;i++)sol[i]=T->mask[ix(dom[i])];
        return true;
    }
    int start=rnd()%30,score=10000,v=-1;
    for(int j=0;j<30;j++){
        int i=j+start;if(i>=30)i-=30;if(!(free&b(i)))continue;
        int s=pc(dom[i])*8-pc(free&nbr[0][i]);
        if(s<score){score=s;v=i;}
    }
    L choices=dom[v];int mark=nt;
    while(choices && budget>0){
        int k=-1,high=-1;
        for(L a=choices;a;a&=a-1){
            int x=ix(a),lo=57,sum=0;
            for(int j:graph->a[v])if(free&b(j)){
                int z=pc(T->rel[0][x]&dom[j]);lo=min(lo,z);sum+=z;
            }
            int h=(64*lo+sum)*8+(rnd()&7);
            if(h>high){high=h;k=x;}
        }
        choices^=l(k);U q=0;
        if(restrict_to(v,l(k),q) && propagate(q) && dfs())return true;
        while(nt>mark){auto [w,d]=trail[--nt];dom[w]=d;}
    }
    return false;
}
bool attempt(int type,int cap){
    T=&targets[type];fill(dom,dom+30,T->all);nt=0;budget=cap;
    U q=0;int v=rnd()%30,w=graph->a[v][rnd()%3];
    assert(restrict_to(v,1,q));
    if(type!=2)assert(restrict_to(w,l(ix(T->rel[0][0])),q));
    return propagate(q) && dfs();
}
void setup(const Dual&D){
    graph=&D;memset(nbr,0,sizeof(nbr));
    for(int v=0;v<30;v++)for(int w:D.a[v]){assert(w<30 && w!=v);nbr[0][v]|=b(w);}
    for(int v=0;v<30;v++){
        assert(pc(nbr[0][v])==3);
        for(int w:D.a[v]){
            assert((nbr[0][w]&b(v)) && !(nbr[0][v]&nbr[0][w]));
            nbr[1][v]|=nbr[0][w];
        }
        nbr[1][v]&=~(b(v)|nbr[0][v]);
    }
}
int main(){
    auto t0=Clock::now();
    for(int i=0;i<4;i++)targets[i].init(i);
    auto graphs=generate();assert(graphs.size()==158428);
    printf("Generation seconds %.2f\n",chrono::duration<double>(Clock::now()-t0).count());fflush(stdout);
    FILE* cert=fopen("cert","wb"),*hard=fopen("hard","wb");assert(cert&&hard);
    int hit[4]{},miss=0,done=0;
    for(int i=0;i<(int)graphs.size();i++){
        if(chrono::duration<double>(Clock::now()-t0).count()>263)break;
        setup(graphs[i]);seed=1u+(i+1)*2654435761u;if(!seed)seed=1;
        int caps[]={140,180,120,800},k=0;
        while(k<4 && !attempt(k,caps[k]))k++;
        if(k==4){
            memset(sol,0,30);miss++;
            assert(fwrite(&i,sizeof(i),1,hard)==1 && fwrite(graph,90,1,hard)==1);
        }else{
            for(int v=0;v<30;v++){
                assert(pc(sol[v])==3);
                for(int w:graph->a[v])assert(!(sol[v]&sol[w]));
            }
            hit[k]++;
        }
        assert(fwrite(graph,90,1,cert)==1 && fwrite(sol,30,1,cert)==1);done++;
    }
    assert(fclose(cert)==0 && fclose(hard)==0);
    printf("Attempted %d of %zu; eight-row certificate target counts C5=%d Petersen=%d circular=%d unrestricted=%d; unresolved among attempted=%d\n",
           done,graphs.size(),hit[0],hit[1],hit[2],hit[3],miss);
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
with tempfile.TemporaryDirectory(prefix="ht30-", dir=".") as name:
    w = Path(name).resolve()
    exe = str(w / "test")
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True, timeout=24)
    subprocess.run([exe], cwd=w, check=True, timeout=270)
    import numpy as np
    raw = (w / "cert").read_bytes()
    print("SHA256 of ordered (90 adjacency bytes,30 mask bytes) records:", hashlib.sha256(raw).hexdigest())
    rec = np.frombuffer(raw, np.uint8).reshape(-1, 120)
    count = 0
    pop = np.array([i.bit_count() for i in range(256)], np.uint8)
    for j in range(0, len(rec), 2048):
        chunk = rec[j:j+2048]
        chunk = chunk[chunk[:, 90] != 0]
        if not len(chunk):
            continue
        a, c = chunk[:, :90].reshape(-1, 30, 3), chunk[:, 90:]
        assert np.all(pop[c] == 3)
        assert not np.any(c[:, :, None] & c[np.arange(len(c))[:, None, None], a])
        count += len(c)
    print("Independent Python verification:", count, "valid covers;", 158428-count, "classes still open.")
    hard = (w / "hard").read_bytes()
    if hard:
        payload = base64.b85encode(zlib.compress(hard, 9)).decode()
        if len(payload) <= 16500:
            print("Unresolved records (little-endian uint32 index + 90 adjacency bytes), zlib/base85:", payload)
        else:
            print("First unresolved zero-based indices:", [int.from_bytes(hard[i:i+4], "little") for i in range(0, min(len(hard), 40*94), 94)])
```

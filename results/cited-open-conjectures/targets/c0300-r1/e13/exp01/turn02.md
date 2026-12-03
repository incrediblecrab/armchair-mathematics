```python
from pathlib import Path
import shutil, subprocess, time

work = Path("ht30-ql7si4wb").resolve()
assert (work / "duals.bin").stat().st_size == 158428 * 90
assert (work / "covers.bin").stat().st_size == 158428 * 30

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
using Byte=unsigned char;
using Clock=chrono::steady_clock;
int pc(L x){return __builtin_popcountll(x);}
int idx(L x){return __builtin_ctzll(x);}
L b(int i){return L(1)<<i;}
struct Target {
    int m=0, chunks;
    Byte mask[56];
    L rel[2][56]{},tab[2][7][256]{},all;
    void init(int type){
        if(type==0){
            for(int i=0;i<8;i++)mask[m++]=((7<<i)|(7>>(8-i)))&255;
        }else if(type==1){
            for(int i=0;i<32;i++)if(pc(i)==2)
                mask[m++]=i|((i&1)?32:(i&2)?64:128);
        }else{
            for(int i=0;i<256;i++)if(pc(i)==3)mask[m++]=i;
        }
        chunks=(m+7)/8;all=b(m)-1;
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)
            if(!(mask[i]&mask[j]))rel[0][i]|=b(j);
        for(int i=0;i<m;i++)for(L t=rel[0][i];t;t&=t-1)
            rel[1][i]|=rel[0][idx(t)];
        for(int r=0;r<2;r++)for(int h=0;h<chunks;h++)for(int s=1;s<256;s++){
            int i=8*h+idx(s);
            tab[r][h][s]=tab[r][h][s&(s-1)]|(i<m?rel[r][i]:0);
        }
    }
    L support(int r,L d)const{
        if(!(d&(d-1)))return rel[r][idx(d)];
        if(chunks==1)return tab[r][0][d];
        L z=0;
        for(int h=0;d && z!=all;h++,d>>=8)z|=tab[r][h][d&255];
        return z;
    }
} targets[3];
Byte adj[30][3],sol[30];
U nbr[2][30],seed;
U rnd(){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
L dom[30];
pair<int,L> trail[1800];
int nt, budget, distances;
const Target *T;
bool restrict_to(int v,L d,U& q){
    L e=dom[v]&d;
    if(!e)return false;
    if(e!=dom[v]){
        assert(nt<1800);trail[nt++]={v,dom[v]};dom[v]=e;q|=U(1)<<v;
    }
    return true;
}
bool propagate(U q){
    while(q){
        int v=idx(q);q&=q-1;
        for(int r=0;r<distances;r++){
            L s=T->support(r,dom[v]);
            if(s==T->all)continue;
            for(U t=nbr[r][v];t;t&=t-1)
                if(!restrict_to(idx(t),s,q))return false;
        }
    }
    return true;
}
bool dfs(){
    if(--budget<0)return false;
    int start=rnd()%30,score=10000,v=-1;
    U free=0;
    for(int i=0;i<30;i++)if(dom[i]&(dom[i]-1))free|=U(1)<<i;
    if(!free){
        for(int i=0;i<30;i++)sol[i]=T->mask[idx(dom[i])];
        return true;
    }
    for(int j=0;j<30;j++){
        int i=(j+start)%30;
        if(!(free&(U(1)<<i)))continue;
        int h=pc(dom[i])*8-pc(free&nbr[0][i]);
        if(h<score){score=h;v=i;}
    }
    L choices=dom[v];int mark=nt;
    while(choices && budget>0){
        int k=-1,high=-1;
        for(L a=choices;a;a&=a-1){
            int x=idx(a),lo=57,sum=0;
            for(int j:adj[v])if(free&(U(1)<<j)){
                int z=pc(T->rel[0][x]&dom[j]);
                lo=min(lo,z);sum+=z;
            }
            int h=(64*lo+sum)*8+(rnd()&7);
            if(h>high){high=h;k=x;}
        }
        choices^=b(k);U q=0;
        if(restrict_to(v,b(k),q) && propagate(q) && dfs())return true;
        while(nt>mark){auto [w,d]=trail[--nt];dom[w]=d;}
    }
    return false;
}
bool try_cover(int type,int cap){
    T=&targets[type];fill(dom,dom+30,T->all);nt=0;budget=cap;
    distances=2;
    U q=0;
    int v=rnd()%30,w=adj[v][rnd()%3];
    assert(restrict_to(v,b(0),q));
    // The full Kneser graph and the Petersen target are edge-transitive.
    // The circular target has two edge orbits, so leave w unrestricted there.
    if(type!=0)assert(restrict_to(w,b(idx(T->rel[0][0])),q));
    return propagate(q) && dfs();
}
void verify(const Byte *g,const Byte *s){
    for(int i=0;i<30;i++){
        assert(pc(s[i])==3);
        for(int j=0;j<3;j++)assert(!(s[i]&s[g[3*i+j]]));
    }
}
int main(){
    for(int i=0;i<3;i++)targets[i].init(i);
    const int N=158428;
    vector<Byte> graphs(N*90),covers(N*30);
    FILE *f=fopen("duals.bin","rb");assert(f);
    assert(fread(graphs.data(),90,N,f)==N);fclose(f);
    f=fopen("covers.bin","r+b");assert(f);
    assert(fread(covers.data(),30,N,f)==N);
    int left=0;
    for(int i=0;i<N;i++){
        if(covers[30*i])verify(&graphs[90*i],&covers[30*i]);
        else left++;
    }
    printf("At entry: %d verified, %d unresolved\n",N-left,left);fflush(stdout);
    auto start=Clock::now();
    for(int pass=0;pass<6 && left;pass++){
        int hit[3]={},miss=0,initial=left;
        for(int i=0;i<N;i++)if(!covers[30*i]){
            if(chrono::duration<double>(Clock::now()-start).count()>263)break;
            memcpy(adj,&graphs[90*i],90);
            memset(nbr,0,sizeof(nbr));
            for(int v=0;v<30;v++)for(int w:adj[v])nbr[0][v]|=U(1)<<w;
            for(int v=0;v<30;v++){
                for(int w:adj[v])nbr[1][v]|=nbr[0][w];
                nbr[1][v]&=~((U(1)<<v)|nbr[0][v]);
            }
            seed=1u+(i+1)*2654435761u+(pass+1)*2246822519u;if(!seed)seed=1;
            int k=0;
            int caps[3]={100+200*pass,150+800*pass,500*(1<<(2*pass))};
            while(k<3 && !try_cover(k,caps[k]))k++;
            if(k==3){miss++;continue;}
            verify(&graphs[90*i],sol);
            memcpy(&covers[30*i],sol,30);
            assert(fseek(f,30L*i,SEEK_SET)==0 && fwrite(sol,30,1,f)==1);
            hit[k]++;left--;
        }
        assert(fflush(f)==0);
        printf("Pass %d: circular %d, Petersen %d, unrestricted %d; failed attempts %d; unattempted %d; remaining %d\n",
               pass,hit[0],hit[1],hit[2],miss,initial-(hit[0]+hit[1]+hit[2]+miss),left);
        fflush(stdout);
        if(chrono::duration<double>(Clock::now()-start).count()>263)break;
    }
    fclose(f);
    printf("Total verified: %d / %d. First unresolved indices:",N-left,N);
    for(int i=0,k=0;i<N && k<12;i++)if(!covers[i*30]){printf(" %d",i);k++;}
    puts("");
}
'''
exe = work / "propcover"
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
               input=src, text=True, check=True, timeout=25)
subprocess.run([str(exe)], cwd=work, check=True, timeout=273)
```

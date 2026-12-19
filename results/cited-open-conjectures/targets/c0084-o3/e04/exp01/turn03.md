```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using P=array<int,2>; using M=array<int,4>; using G=array<int,3>;
using U=uint64_t;
P act(M m,P p){return {m[0]*p[0]+m[1]*p[1],m[2]*p[0]+m[3]*p[1]};}
P row(P p,M m){return {p[0]*m[0]+p[1]*m[2],p[0]*m[1]+p[1]*m[3]};}
M mul(M m,M n){
    auto a=row({m[0],m[1]},n),b=row({m[2],m[3]},n);
    return {a[0],a[1],b[0],b[1]};
}
int pc(U u){return __builtin_popcountll(u);}
int main(){
    constexpr int C=23,N=16*C+6,H=10;
    M id={1,0,0,1},s0={1,0,-3,-1},s1={-1,0,3,1},s2={1,1,0,-1};
    vector<M> F={id}; vector<int> fl={0}; map<M,int> fi={{id,0}};
    for(int q=0;q<(int)F.size();q++)for(M s:{s1,s2}){
        M v=mul(F[q],s);
        if(!fi.count(v)){fi[v]=F.size();F.push_back(v);fl.push_back(fl[q]+1);}
    }
    assert(F.size()==12); int tab[12][12];
    for(int i=0;i<12;i++)for(int j=0;j<12;j++)tab[i][j]=fi.at(mul(F[i],F[j]));
    P roots[6]={{1,0},{0,1},{1,1},{2,1},{3,1},{3,2}},cor[6];
    int rf[6],eps[6][12];
    for(int j=0;j<6;j++){
        P b=roots[j]; int found=0;
        for(int i=0;i<12;i++)if(fl[i]%2 && row(b,F[i])==P{-b[0],-b[1]}){
            rf[j]=i; ++found; M r=F[i];
            P c=b[0]?P{(1-r[0])/b[0],-r[2]/b[0]}:P{-r[1]/b[1],(1-r[3])/b[1]};
            assert((r==M{1-c[0]*b[0],-c[0]*b[1],-c[1]*b[0],1-c[1]*b[1]}));
            cor[j]=c;
        }
        assert(found==1);
        for(int i=0;i<12;i++){
            P v=row(b,F[i]);
            assert(v[0]+v[1]!=0 && abs(v[0]+v[1])<12);
            eps[j][i]=(v[0]+v[1]<0);
        }
    }
    vector<G> g={{0,0,0}}; map<G,int> index={{g[0],0}};
    vector<int> start={0,1},L={0},parent={-1},letter={-1};
    int gens[3]={fi.at(s0),fi.at(s1),fi.at(s2)};
    for(int n=0;n<N;n++){
        for(int u=start[n];u<start[n+1];u++)for(int s=0;s<3;s++){
            auto [a,b,v]=g[u];
            G y={a+(s==0?F[v][1]:0),b+(s==0?F[v][3]:0),tab[v][gens[s]]};
            if(index.emplace(y,g.size()).second){
                g.push_back(y);L.push_back(n+1);parent.push_back(u);letter.push_back(s);
            }
        }
        start.push_back(g.size());
    }
    auto word=[&](int u){
        string s; for(;parent[u]>=0;u=parent[u])s.push_back('0'+letter[u]);
        reverse(s.begin(),s.end()); return s;
    };
    int V=g.size(),a0=0,a1=0,b0=0,b1=0;
    for(auto [a,b,v]:g){a0=min(a0,a);a1=max(a1,a);b0=min(b0,b);b1=max(b1,b);}
    vector<int> idx((a1-a0+1)*(b1-b0+1)*12,-1);
    auto slot=[&](int a,int b,int v){return ((a-a0)*(b1-b0+1)+b-b0)*12+v;};
    for(int u=0;u<V;u++){auto [a,b,v]=g[u];idx[slot(a,b,v)]=u;}
    index.clear();
    vector<vector<int>> up(V),tops(N+1); vector<P> dom(V);
    int nt=0;
    for(int u=0;u<V;u++){
        auto [a,b,v]=g[u];
        int ell=0;
        for(int j=0;j<6;j++){
            P r=roots[j],c=cor[j]; int k0=r[0]*a+r[1]*b;
            int kf=k0-eps[j][v];
            ell+=abs(kf);
            // Mirrors at integer k strictly separating p=(1,1)/12 and u(p).
            for(int k=min(0,kf)+1;k<=max(0,kf);k++){
                int A=a+(k-k0)*c[0],B=b+(k-k0)*c[1];
                assert(a0<=A && A<=a1 && b0<=B && B<=b1);
                int y=idx[slot(A,B,tab[rf[j]][v])];
                assert(y>=0 && L[y]<L[u] && (L[u]-L[y])%2);
                if(L[u]-L[y]<=H)up[y].push_back(u);
            }
        }
        assert(ell==L[u]);
        P d=act(F[v],{1,1}),p={12*a+d[0],12*b+d[1]};
        int chambers=0;
        for(int i=0;i<12;i++){
            P q=act(F[i],p); if(q[0]<=0 || q[1]<=0)continue;
            ++chambers; auto [A,B]=dom[u]=act(F[i],{a,b});
            assert(A>=0 && B>=0 && 10*A+6*B+fl[i]-fl[tab[i][v]]==ell);
            if(A<=C && B<=C){tops[ell].push_back(u);++nt;}
        }
        assert(chambers==1);
    }
    cout<<"ball size "<<V<<", clipped top representatives "<<nt<<endl;
    assert(nt==144*C*C+144*C+12);
    struct Masks {U inc,pos,nbr,above;};
    vector<Masks> m(V);
    long long stats[H+1][12]={},low[H+1][7]={};
    bool shown[H+1][5]={},badshown=false;
    for(int phase=0;phase<2;phase++){
        int h0=phase?9:5,h1=phase?10:8;
        for(int n=h0;n<=N;n++)for(int b=0;b<(int)tops[n].size();b+=64){
            fill(m.begin()+start[n],m.begin()+start[n+1],Masks{});
            for(int j=b;j<min(b+64,(int)tops[n].size());j++)
                m[tops[n][j]].inc=U(1)<<(j-b);
            for(int h=1;h<=min(n,h1);h++)for(int x=start[n-h];x<start[n-h+1];x++){
                U in=0,det=0,cover=0,two=0,above=0,planes[16]={},rises[5]={};
                int used=0;
                for(int y:up[x]){
                    if(L[y]>n)break;
                    U z=m[y].inc; if(!z)continue;
                    int rise=L[y]-L[x];
                    if(rise==1){in|=z;cover|=m[y].pos;two|=m[y].nbr;above|=m[y].above;}
                    det|=m[y].pos; rises[rise/2]|=m[y].pos;
                    int k=0;
                    while(z && k<used){U old=planes[k];planes[k++]^=z;z&=old;}
                    if(z){assert(used<16);planes[used++]=z;}
                }
                U eq=in,pos=0;
                for(int k=max(used,4)-1;k>=0;k--){
                    if((h>>k)&1)eq&=planes[k];
                    else {pos|=eq&planes[k];eq&=~planes[k];}
                }
                assert((eq|pos)==in);
                m[x]={in,pos,det,above|pos};
                if(h<h0)continue;
                U vals[7]={in,eq,eq&above,eq&above&~cover,eq&two,eq&two&~det,eq&above&~det};
                for(int i=0;i<7;i++){
                    stats[h][i]+=pc(vals[i]);
                    if(n<=42)low[h][i]+=pc(vals[i]);
                }
                if(vals[6] && !badshown){
                    int w=tops[n][b+__builtin_ctzll(vals[6])];
                    cout<<"CANDIDATE h="<<h<<" w="<<word(w)<<" x="<<word(x)<<endl;
                    badshown=true;
                }
                U rest=eq&above;
                for(int k=0;k<5;k++){
                    U hit=rest&rises[k]; rest&=~hit; stats[h][7+k]+=pc(hit);
                    if(k && !shown[h][k]){
                        while(hit){
                            int w=tops[n][b+__builtin_ctzll(hit)];
                            if(dom[w][0] && dom[w][1]){
                                cout<<"interior near miss h="<<h<<" shortest detector rise="<<2*k+1
                                    <<" dom=("<<dom[w][0]<<","<<dom[w][1]<<") w="<<word(w)
                                    <<" x="<<word(x)<<endl;
                                shown[h][k]=true;break;
                            }
                            hit&=hit-1;
                        }
                    }
                }
                assert(rest==vals[6]);
            }
        }
        cout<<"h: pairs zero zeroAbove coverMiss zeroTwo localFail anyFail; "
              "shortest detector rise 1 3 5 7 9"<<endl;
        for(int h=h0;h<=h1;h++){
            cout<<h<<":";for(auto a:stats[h])cout<<" "<<a;cout<<endl;
            cout<<"  length<=42:";for(auto a:low[h])cout<<" "<<a;cout<<endl;
        }
    }
}
'''
with TemporaryDirectory() as td:
    exe = str(Path(td)/"g2")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-o",exe,"-"],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```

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
#include <queue>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Bits=array<U,2>;
using Row=array<int,6>;
constexpr int N=80;
constexpr U ALL=~U(0);
int rad[]={1,1,2,3}, D[66][66], port[6][6];
int groups[2][3]={{0,3,4},{1,2,5}}, ep[3][2]={{0,1},{0,2},{1,2}}, h[2][3];
vector<int> g[66];
struct Part {vector<int> vs; vector<Row> rows;};
Part pent[6],pr[2][3];
void edge(int x,int y){g[x].push_back(y);g[y].push_back(x);}
void fillrows(Part &p,Row &r,int i=0){
    if(i==(int)p.vs.size()){p.rows.push_back(r);return;}
    for(int c=0;c<4;c++){
        bool b=true;
        for(int j=0;j<i;j++)if(r[j]==c && D[p.vs[i]][p.vs[j]]<=rad[c])b=false;
        if(b){r[i]=c;fillrows(p,r,i+1);}
    }
}
bool good(const Part&a,const Row&x,const Part&b,const Row&y){
    for(int i=0;i<(int)a.vs.size();i++)for(int j=0;j<(int)b.vs.size();j++)
        if(x[i]==y[j] && D[a.vs[i]][b.vs[j]]<=rad[x[i]])return false;
    return true;
}
void build(string last){
    string rows[]={"13524","02345","01345","01425","01235",last};
    for(auto &a:g)a.clear();
    for(int i=0;i<6;i++){
        pent[i]=Part{};
        for(int k=0;k<5;k++){
            int v=5*i+k;pent[i].vs.push_back(v);port[i][rows[i][k]-'0']=v;
            edge(v,5*i+(k+1)%5);
        }
    }
    int z=30;
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
        int ss=-1,ee=-1;
        for(int s=0;s<2;s++)for(int e=0;e<3;e++)
            if(groups[s][ep[e][0]]==i && groups[s][ep[e][1]]==j)ss=s,ee=e;
        if(ss<0){edge(port[i][j],port[j][i]);continue;}
        h[ss][ee]=z;auto &p=pr[ss][ee];p=Part{};
        for(int k=0;k<6;k++){
            p.vs.push_back(z+k);edge(z+k,z+3*(k/3)+(k+1)%3);
        }
        edge(port[i][j],z);edge(port[j][i],z+3);edge(z+1,z+4);edge(z+2,z+5);
        z+=6;
    }
    assert(z==66);
    for(int i=0;i<66;i++){
        assert(g[i].size()==3);
        fill(D[i],D[i]+66,-1);D[i][i]=0;queue<int>q;q.push(i);
        while(!q.empty()){
            int u=q.front();q.pop();
            for(int v:g[u])if(D[i][v]<0)D[i][v]=D[i][u]+1,q.push(v);
        }
        assert(*min_element(D[i],D[i]+66)>=0);
    }
    Row r{};
    for(auto &p:pent){fillrows(p,r);assert(p.rows.size()==N);}
    for(auto &a:pr)for(auto &p:a)fillrows(p,r);
}
struct Side{
    vector<U> acc;
    vector<unsigned char> free,code;
    int digit[3][N]{};
};
Side project(int s){
    Side out;
    unsigned allowed[3][N][N]={};
    bool bfree[3][N][N]={};
    int modes[27][3];
    for(int m=0;m<27;m++){
        int v=m;for(int e=0;e<3;e++){modes[m][e]=v%3;v/=3;}
    }
    for(int j=0;j<3;j++){
        int t=groups[s][j];auto &p=pent[t];
        for(int i=0;i<N;i++)for(int k=0;k<3;k++){
            int other=groups[1-s][k],v=port[t][other];
            if(p.rows[i][v-5*t]==3){assert(!out.digit[j][i]);out.digit[j][i]=k+1;}
        }
    }
    for(int e=0;e<3;e++){
        auto &p=pr[s][e];int a=ep[e][0],b=ep[e][1];
        const Part &l=pent[groups[s][a]],&r=pent[groups[s][b]];
        vector<vector<bool>> lk(N),rk(N);
        for(int i=0;i<N;i++)for(auto &x:p.rows){
            lk[i].push_back(good(l,l.rows[i],p,x));
            rk[i].push_back(good(r,r.rows[i],p,x));
        }
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(good(l,l.rows[i],r,r.rows[j])){
            bool use[3]={};
            for(int k=0;k<(int)p.rows.size();k++)if(lk[i][k] && rk[j][k]){
                auto &x=p.rows[k];assert(!(x[0]==3 && x[3]==3));
                use[x[0]==3?1:x[3]==3?2:0]=true;
                if(find(x.begin(),x.end(),3)==x.end()){
                    assert(x[0]==2 && x[3]==2);bfree[e][i][j]=true;
                }
            }
            for(int m=0;m<27;m++)if(use[modes[m][e]])allowed[e][i][j]|=1u<<m;
        }
        for(int x:p.vs){
            for(int v:pent[groups[s][3-a-b]].vs)assert(D[x][v]>3);
            for(int k=0;k<3;k++)for(int v:pent[groups[1-s][k]].vs)if(D[x][v]<=3){
                assert(D[x][v]==3 && (x==h[s][e] || x==h[s][e]+3));
                int j=0;while(j<3 && port[groups[1-s][k]][groups[s][j]]!=v)j++;
                assert(j<3);
            }
            for(int f=0;f<3;f++){
                for(int y:pr[1-s][f].vs)assert(D[x][y]>3);
                if(f!=e)for(int y:pr[s][f].vs)if(D[x][y]<=3)
                    assert(D[x][y]==3 && (x==h[s][e]||x==h[s][e]+3) &&
                           (y==h[s][f]||y==h[s][f]+3));
            }
        }
    }
    U accepts[27]={};
    for(int m=0;m<27;m++){
        vector<int> bs;
        for(int e=0;e<3;e++)if(modes[m][e])
            bs.push_back(h[s][e]+3*(modes[m][e]-1));
        bool possible=true;
        for(int x:bs)for(int y:bs)if(x!=y && D[x][y]<=3)possible=false;
        if(!possible)continue;
        for(int k=0;k<64;k++){
            bool ok=true;
            for(int j=0;j<3;j++){
                int d=(k>>(2*j))&3;
                if(d)for(int x:bs)if(D[x][port[groups[1-s][j]][groups[s][d-1]]]<=3)ok=false;
            }
            if(ok)accepts[m]|=U(1)<<k;
        }
    }
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)for(int k=0;k<N;k++){
        unsigned m=allowed[0][i][j]&allowed[1][i][k]&allowed[2][j][k];
        U a=0;
        for(;m && a!=ALL;m&=m-1)a|=accepts[__builtin_ctz(m)];
        out.acc.push_back(a);
        out.free.push_back(bfree[0][i][j] && bfree[1][i][k] && bfree[2][j][k]);
        out.code.push_back(out.digit[0][i]+4*out.digit[1][j]+16*out.digit[2][k]);
    }
    return out;
}
U countproj(const Side &l,const Side &r,int s,bool freeonly){
    vector<Bits> rhs(64*N*N,Bits{});
    for(int i=0,t=0;i<N;i++)for(int j=0;j<N;j++)for(int k=0;k<N;k++,t++){
        U allowed=freeonly?(r.free[t]?ALL:0):r.acc[t];
        for(U a=allowed;a;a&=a-1)rhs[(__builtin_ctzll(a)*N+i)*N+j][k/64]|=U(1)<<(k%64);
    }
    Bits cross[3][3][N]={}, third[16]={};
    for(int u=0;u<3;u++)for(int v=0;v<3;v++){
        const auto &p=pent[groups[s][u]],&q=pent[groups[1-s][v]];
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(good(p,p.rows[i],q,q.rows[j]))
            cross[u][v][i][j/64]|=U(1)<<(j%64);
    }
    for(int m=0;m<16;m++)for(int k=0;k<N;k++)if((m>>r.digit[2][k])&1)
        third[m][k/64]|=U(1)<<(k%64);
    U total=0;
    for(int i=0,t=0;i<N;i++)for(int j=0;j<N;j++)for(int k=0;k<N;k++,t++){
        const auto &row=pent[groups[s][0]].rows[i];
        auto first=find_if(row.begin(),row.begin()+5,[](int c){return c<2;});
        assert(first!=row.begin()+5);
        if(*first==1)continue;
        U a=freeonly?(l.free[t]?ALL:0):l.acc[t];if(!a)continue;
        Bits b[3];
        for(int v=0;v<3;v++)for(int z=0;z<2;z++)
            b[v][z]=cross[0][v][i][z]&cross[1][v][j][z]&cross[2][v][k][z];
        for(int z=0;z<2;z++)for(U x=b[0][z];x;x&=x-1){
            int ii=64*z+__builtin_ctzll(x);
            for(int w=0;w<2;w++)for(U y=b[1][w];y;y&=y-1){
                int jj=64*w+__builtin_ctzll(y);
                const Bits &q=rhs[(int(l.code[t])*N+ii)*N+jj];
                int base=r.digit[0][ii]+4*r.digit[1][jj];
                U v=a>>base;
                int m=(v&1)|((v>>15)&2)|((v>>30)&4)|((v>>45)&8);
                total+=__builtin_popcountll(b[2][0]&q[0]&third[m][0])+
                       __builtin_popcountll(b[2][1]&q[1]&third[m][1]);
            }
        }
    }
    return 2*total;
}
int main(){
    for(string last:{"01234","01324"}){
        build(last);
        auto l=project(0),r=project(1);
        for(bool f:{false,true}){
            U n=countproj(l,r,0,f);
            assert(n==countproj(r,l,1,f));
            cout<<last<<(f?" all six prisms B-free ":" unrestricted ")<<n<<endl;
        }
    }
}
'''
with TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/'prism.cpp').write_text(src)
    subprocess.run(['g++','-O3','-march=native','-std=c++17',str(p/'prism.cpp'),'-o',str(p/'prism')],check=True)
    subprocess.run([str(p/'prism')],check=True)
```

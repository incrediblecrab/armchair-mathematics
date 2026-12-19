```python
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

# Classify all four tile multisets at h=2, without fixing their first coordinates.
# A polynomial support is an integer whose bit j records feasibility of degree j.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U = uint32_t;
using L = uint64_t;
struct Mat { U x[3][3]{}; };
using Tile = array<int,4>;
vector<Tile> t;
map<Tile,int> id;
Mat m[495][3];
L maskE[495][3];
bool balanced[495];
int tr[495][4];
U conv[512][32], rev12[8192];
U mul(U a,U b) {
    U v=0;
    for (;a;a&=a-1) v |= b << __builtin_ctz(a);
    return v;
}
Mat append(const Mat& a,const Mat& b) {
    Mat p;
    for(int u=0;u<3;u++) for(int v=0;v<3;v++)
        p.x[u][v]=conv[a.x[u][0]][b.x[0][v]] |
                  conv[a.x[u][1]][b.x[1][v]] |
                  conv[a.x[u][2]][b.x[2][v]];
    return p;
}
bool open15(const Mat& p) {
    for(int i=0;i<3;i++)
        if(p.x[0][i] & (rev12[p.x[i][0]]<<3)) return true;
    return false;
}
L environment(const Mat& p,int d) {
    L mask=0;
    for(int u=0;u<3;u++) for(int v=0;v<3;v++) {
        U w=0;
        for(int i=0;i<3;i++) w |= mul(p.x[v][i],p.x[i][u]);
        for(int j=0;j<=4;j++) if((w>>(d-j))&1) mask |= L(1)<<(5*(3*u+v)+j);
    }
    return mask;
}
void show(int a,int b,int c,int e) {
    for(int i:{a,b,c,e}) {
        cout<<" (";
        for(int j:t[i]) cout<<j;
        cout<<")";
    }
}
int main() {
    for(int i=0;i<=8;i++) for(int j=i;j<=8;j++)
    for(int k=j;k<=8;k++) for(int l=k;l<=8;l++) {
        Tile z={i,j,k,l}; id[z]=t.size(); t.push_back(z);
    }
    for(int i=0;i<495;i++) {
        Tile z=t[i];
        for(int s=0;s<4;s++) {
            Tile v=z;
            for(int& j:v) j=3*((1+(s&1))*(j/3)%3)+((1+(s>>1))*(j%3)%3);
            sort(v.begin(),v.end()); tr[i][s]=id.at(v);
        }
        balanced[i]=z[0]!=0 && z[0]==z[1] && z[2]==z[3] &&
                    (z[0]/3+z[2]/3)%3==0 && (z[0]%3+z[2]%3)%3==0;
        for(int s=0;s<16;s++) {
            int a=0,b=0,j=__builtin_popcount(s);
            for(int w=0;w<4;w++) if(s>>w&1) {a+=z[w]/3; b+=z[w]%3;}
            for(int k=0;k<3;k++) {
                int u=(15-a-k)%3,v=b%3;
                m[i][k].x[u][v]|=1u<<j;
                maskE[i][k]|=L(1)<<(5*(3*u+v)+j);
            }
        }
    }
    for(U i=0;i<512;i++) for(U j=0;j<32;j++) conv[i][j]=mul(i,j);
    for(U i=1;i<8192;i++) rev12[i]=(rev12[i/2]>>1)|((i&1)<<12);
    L triples=0,allh=0,open=0,passed=0,marked=0,joint=0,byBal[5]{};
    int examples=0;
    for(int a=0;a<495;a++) for(int b=0;b<495;b++) {
        // Independent sign changes on coordinates of types A,B,C; use A's sign on E.
        int ties[8],nt=0;
        bool canonical=true;
        for(int s=0;s<8;s++) {
            int aa=tr[a][s&3], bb=tr[b][(s>>1)&3];
            if(aa<a || (aa==a && bb<b)) {canonical=false;break;}
            if(aa==a && bb==b) ties[nt++]=((s>>2)&1)+2*(s&1);
        }
        if(!canonical) continue;
        Mat ab=append(m[a][0],m[b][0]);
        for(int c=0;c<495;c++) {
            int stabilizer=0;
            for(int j=0;j<nt;j++) {
                int cc=tr[c][ties[j]];
                if(cc<c) {stabilizer=0;break;}
                stabilizer+=(cc==c);
            }
            if(!stabilizer) continue;
            int wt=8/stabilizer;
            triples+=wt;
            Mat p=append(ab,m[c][0]);
            if(open15(p)) {
                open+=wt;
                if((p.x[0][0]>>6)&1) allh+=wt;
                continue;
            }
            L env=environment(p,15);
            vector<int> es;
            for(int e=0;e<495;e++) if(!(env & maskE[e][0])) {
                es.push_back(e);
                passed+=wt;
                int nb=balanced[a]+balanced[b]+balanced[c]+balanced[e];
                byBal[nb]+=wt;
                if(nb!=4 && examples<6) {
                    cout<<"exceptional unmarked survivor:";show(a,b,c,e);cout<<"\n";
                    examples++;
                }
            }
            if(es.empty()) continue;
            for(int x=0;x<3;x++) for(int y=0;y<3;y++) {
                Mat ab1=append(m[a][x],m[b][y]);
                for(int z=0;z<3;z++) {
                    L env1=environment(append(ab1,m[c][z]),14);
                    for(int e:es) for(int w=0;w<3;w++) {
                        marked+=wt;
                        if(!(env1 & maskE[e][w])) {
                            if(!joint) {
                                cout<<"first joint zero:";show(a,b,c,e);
                                cout<<" marker "<<x<<y<<z<<w<<"\n";
                            }
                            joint+=wt;
                        }
                    }
                }
            }
        }
    }
    assert(triples==495LL*495*495 && marked==81*passed);
    cout<<"triples "<<triples<<"; complete templates "<<triples*495<<"\n";
    cout<<"triples with degree 15 from state 0 to 0 in two periods "<<open<<"\n";
    cout<<"also with degree 6 from 0 to 0 in one period (all h>=2 ruled out for every E) "<<allh<<"\n";
    cout<<"unmarked zeros "<<passed<<"; by number of balanced inverse-pair tiles:";
    for(L x:byBal) cout<<" "<<x;
    cout<<"\nmarker assignments on survivors "<<marked<<"; joint zeros "<<joint<<"\n";
}
'''
with TemporaryDirectory() as d:
    p = Path(d)
    (p / "test.cpp").write_text(src)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++17", str(p / "test.cpp"), "-o", str(p / "test")], check=True)
    subprocess.run([str(p / "test")], check=True)
```

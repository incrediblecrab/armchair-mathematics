```python
import subprocess, tempfile
from pathlib import Path

# Screen all possible labelled ten-cell cores simultaneously. If H is the
# kernel of the augmented label map (x -> (sum x_i g_i, sum x_i)), H
# contains a free rank-four summand. Its ternary reduction W is a [10,4]
# code in the sum-zero hyperplane. Each w in W gives 3w in H, selectable
# from the eight copies of every type. A digit sum of 15 therefore kills
# the whole core. Coordinate permutations here permute the ten types,
# not the four rows or six columns; no coordinate sign changes are allowed.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <vector>
using namespace std;
using K=uint64_t;
using A=array<int,6>;using C=array<int,10>;
int pw[]={1,3,9,27,81,243,729};
int add4[81][81],neg4[81],plus6[729][729],neg6[729],wt[729];
vector<int> choices;
set<K> all;
K key(A a){sort(a.begin(),a.end());K k=0;for(int z:a)k=(k<<7)|z;return k;}
A decode(K k){A a;for(int j=5;j>=0;j--){a[j]=k&127;k>>=7;}return a;}
void gen(int i,A cols,const vector<pair<int,int>>&span){
    if(i==4){all.insert(key(cols));return;}
    for(int row:choices){
        bool ok=true;
        for(int j=1;j<6;j++)if(cols[j-1]==cols[j] && row/pw[j-1]%3>row/pw[j]%3){ok=false;break;}
        if(!ok)continue;
        vector<pair<int,int>> nspan=span;
        for(auto [s,w]:span){
            int a=plus6[s][row],b=plus6[s][neg6[row]];
            if(w+1+wt[a]==15 || w+2+wt[b]==15){ok=false;break;}
            nspan.push_back({a,w+1});nspan.push_back({b,w+2});
        }
        if(!ok)continue;
        A next=cols;for(int j=0;j<6;j++)next[j]=3*cols[j]+row/pw[j]%3;
        gen(i+1,next,nspan);
    }
}
vector<K> neighbors(K k){
    A a=decode(k);vector<K> o;
    // Relabel basis coordinates, or replace one basis column by a
    // nonbasis column having a unit in the pivot row. These moves connect
    // all ordered information sets by basis exchange.
    for(int i=0;i<4;i++){
        if(i<3){
            A b=a;
            for(int &x:b){int u=x/pw[i]%3,v=x/pw[i+1]%3;x+=(v-u)*(pw[i]-pw[i+1]);}
            o.push_back(key(b));
        }
        for(int j=0;j<6;j++){
            int y=a[j],v=y/pw[i]%3;if(!v)continue;
            A b=a;b[j]=pw[i];
            for(int &x:b){
                int f=(x/pw[i]%3)*v%3;
                int t=f==0?0:f==1?neg4[y]:y;
                x=add4[add4[x][t]][f*pw[i]];
            }
            o.push_back(key(b));
        }
    }
    return o;
}
int main(){
    for(int x=0;x<729;x++){
        for(int i=0;i<6;i++)wt[x]+=x/pw[i]%3;
        for(int y=0;y<729;y++){
            int z=0;for(int i=0;i<6;i++)z+=((x/pw[i]+y/pw[i])%3)*pw[i];
            plus6[x][y]=z;if(x<81&&y<81)add4[x][y]=z;
        }
        neg6[x]=plus6[x][x];if(x<81)neg4[x]=neg6[x];
        if(wt[x]%3==2)choices.push_back(x);
    }
    gen(0,A{},{{0,0}});
    cout<<"systematic presentations modulo permutation of six nonbasis columns "<<all.size()<<'\n';
    int nc=0;map<int,int> hist;
    while(!all.empty()){
        K k=*all.begin();all.erase(k);queue<K> q;q.push(k);int count=0;
        while(!q.empty()){
            K x=q.front();q.pop();count++;
            for(auto y:neighbors(x))if(all.erase(y))q.push(y);
        }
        A a=decode(k);C cols={1,3,9,27};copy(a.begin(),a.end(),cols.begin()+4);
        int circ=0;
        for(int u=1;u<81;u++){
            int pos=0,neg=0;
            for(int x:cols){
                int v=0;for(int j=0;j<4;j++)v+=(x/pw[j]%3)*(u/pw[j]%3);
                pos+=v%3==1;neg+=v%3==2;
            }
            assert((pos+2*neg)%3==0 && pos+2*neg!=15);
            if(pos==neg && pos>=2 && pos<=4)circ|=1<<(pos-2);
        }
        hist[circ]++;
        cout<<"class "<<nc++<<" presentations "<<count<<" alternating-cycle mask "<<circ<<" columns";
        for(int x:cols)cout<<' '<<x;cout<<'\n';
    }
    cout<<"classes "<<nc<<" cycle masks:";for(auto [m,n]:hist)cout<<' '<<m<<':'<<n;cout<<'\n';
}
'''
with tempfile.TemporaryDirectory(dir=".") as t:
    p=Path(t).resolve()
    (p/"code.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","code.cpp","-o","code"],cwd=p,check=True)
    out=subprocess.check_output([str(p/"code")],cwd=p,text=True,timeout=240)
    lines=out.splitlines()
    print(lines[0])
    if len(lines)<=220: print("\n".join(lines[1:-1]))
    else:
        import base64,zlib
        print("class representatives (six nonbasis columns per class, base85(zlib(bytes))):",
              base64.b85encode(zlib.compress(bytes(int(v) for line in lines[1:-1]
                  for v in line.split(" columns ")[1].split()[4:]),9)).decode())
    print(lines[-1])
```

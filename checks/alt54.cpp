#include <cstdio>
#include <cstdint>
using Mask=__uint128_t;
void grow(int lo,int hi,int count,Mask a,Mask sums){
 int score=__builtin_popcountll((uint64_t)sums)+__builtin_popcountll((uint64_t)(sums>>64));
 if(score+55-count*(count+1)/2<54)return;
 if(count==10){
  printf("%d",score);
  for(int j=1;j<=56;j++)if((a>>j)&1)printf(" %d",j);
  puts("");return;
 }
 if(hi-lo+1<10-count)return;
 // Choose alternately smallest and largest remaining member.
 for(int i=lo;i<=hi;i++){
  Mask b=a|(Mask(1)<<i);
  if(count%2==0)grow(i+1,hi,count+1,b,sums|(b<<i));
  else grow(lo,i-1,count+1,b,sums|(b<<i));
 }
}
int main(){
 for(int d=10;d<=56;d++){
  Mask m=(Mask(1)<<d)|2;
  grow(2,d-1,2,m,(m<<1)|(m<<d));
 }
}

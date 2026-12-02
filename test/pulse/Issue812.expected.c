/* krml header omitted for test repeatability */


#include "Issue812.h"

int32_t Issue812_tern(int32_t n)
{
  int32_t _return;
  bool _return1 = false;
  int32_t i = n;
  if (n > 0)
    while (true)
    {
      bool ite;
      if (_return1)
        ite = false;
      else
      {
        int32_t __anf0 = i;
        ite = __anf0 > 0;
      }
      if (!ite)
        break;
      int32_t v = i;
      if (v == 7)
      {
        _return = 7;
        _return1 = true;
      }
      if (!_return1)
        i = v - 1;
    }
  if (!_return1)
    _return = 0;
  return _return;
}


module ReadonlyReturnUse

#lang-pulse
open Pulse.Lib.Pervasives

ghost
fn noop ()
  requires emp
  ensures emp
{
  ()
}

(* After erasure, the body is `if b then () else ()`. KaRaMeL emits nothing
   for it, so `b` must be marked as possibly unused. *)
fn check (b: bool)
  requires emp
  ensures emp
{
  if (b) { noop () }
}

//! Common function construction.

use super::*;
use crate::core::TypedBinder;

impl<F: CoreLoweringFamily> CoreElaborator<F> {
    pub(super) fn construct_function(
        &mut self,
        parameter: TypedBinder,
        body: NodeId,
        ty: Type,
        origin: Origin,
    ) -> Result<NodeId, TypeError> {
        Ok(self.builder.function(parameter, body, ty, origin)?)
    }
}
